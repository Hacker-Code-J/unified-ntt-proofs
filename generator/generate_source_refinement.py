#!/usr/bin/env python3
"""Generate common source-trace to frozen split-tree reference proofs.

Source arrays are projected at checked tree offsets. No old algorithm-specific
polynomial bridge, source binding or final correctness result is imported.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

import generate_source_composition as composition

LAB = Path(__file__).resolve().parent
CASES = LAB / "source_refinement_cases.json"
OUTPUT = LAB / "generated/source-refinement"
KEYS = {"label", "composition_label", "reference_stem", "adapter_kind",
        "observe", "external_adapter"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load_cases(path=CASES):
    document = json.loads(Path(path).read_text())
    require(set(document) == {"schema_version", "composition_cases_sha256",
                              "chunk_size", "cases"}, "invalid refinement schema")
    require(type(document["schema_version"]) is int
            and document["schema_version"] == 1, "unsupported refinement schema")
    require(document["composition_cases_sha256"] == digest(composition.CASES),
            "frozen source composition cases changed")
    size = document["chunk_size"]
    require(type(size) is int and 1 <= size <= 32, "invalid leaf chunk size")
    cases = document["cases"]
    require(isinstance(cases, list) and cases, "empty refinement cases")
    require(len({c["label"] for c in cases}) == len(cases), "duplicate labels")
    return [prepare_case(c, size) for c in cases]


def prepare_case(case, chunk_size=32):
    require(set(case) == KEYS, "unknown or missing refinement fields")
    for name in ("label", "composition_label", "reference_stem", "observe"):
        composition.ident(case[name])
    require("." not in case["label"] and "." not in case["reference_stem"],
            "output/theory stem cannot contain namespace")
    matches = [c for c in composition.load_cases()
               if c["label"] == case["composition_label"]]
    require(len(matches) == 1, "composition label does not select one case")
    p = composition.prepare_case(matches[0])
    kind = case["adapter_kind"]
    require(kind in {"byte_binary", "external_word"}, "invalid representation adapter")
    if kind == "byte_binary":
        require(p["adapter"]["buffer_kind"] == "bytes"
                and all(s["radix"] == 2 for s in p["stages"]),
                "not a binary byte adapter")
        require(case["external_adapter"] is None
                and case["observe"] == p["adapter"]["root_namespace"] + ".observe",
                "byte observation does not match source contract")
    else:
        composition.ident(case["external_adapter"])
        require(p["adapter"]["buffer_kind"] == "word_array"
                and case["observe"] == case["external_adapter"] + ".observe",
                "word observation does not match external adapter")
    d = p["profile"]["leaf_degree"]
    tree = p["tree"]
    paths = []
    for k, path in enumerate(tree["leaf_paths"]):
        require(tree["nodes"][path[0]]["offset"] == 0, "nonzero input slice")
        require(tree["nodes"][path[-1]]["offset"] == d * k, "noncanonical leaf offset")
        edges = []
        for level, (parent_id, child_id) in enumerate(zip(path, path[1:])):
            parent, child = tree["nodes"][parent_id], tree["nodes"][child_id]
            width, radix = child["degree"], p["stages"][level]["radix"]
            require(width % d == 0 and width > 0, "invalid component stride")
            b = tree["levels"][level].index(parent_id)
            side = child["child_index"]
            require(parent["offset"] == radix * width * b
                    and child["offset"] == parent["offset"] + width * side,
                    "source/tree coordinate disagreement")
            edges.append({"level": level, "radix": radix, "width": width,
                          "h": width // d, "parentbase": parent["offset"],
                          "childbase": child["offset"], "b": b, "side": side,
                          "root": child["value"]})
        paths.append(edges)
    data_path = LAB / "generated/split-tree" / (case["reference_stem"] + "Data.ec")
    data = data_path.read_text()
    for key, value in {"q": p["profile"]["q"], "n": p["profile"]["n"],
                       "d": d, "blocks": p["profile"]["n"] // d,
                       "leaf_count": len(paths)}.items():
        require(re.search(rf"^op {key} : int = {value}\.$", data, re.M),
                f"frozen reference {key} differs")
    for k, edges in enumerate(paths):
        m = re.search(
            rf"^op leaf_path_{k} : instruction list = \[(.*?)\]\.$", data, re.M
        )
        require(m is not None, "missing frozen path")
        actual = [tuple(map(int, group))
                  for group in re.findall(r"\((\d+),(\d+),(\d+)\)", m[1])]
        expected = [(e["radix"], e["h"], e["root"]) for e in edges]
        require(actual == expected, "frozen path instruction differs from source tree")
    return {**case, "source": p, "paths": paths, "chunk_size": chunk_size}


def symbols(case):
    p = case["source"]
    return ("SourceComposition_" + case["composition_label"],
            "SourceRefinement_" + case["label"] + "Adapter",
            case["reference_stem"] + "Data", case["reference_stem"] + "Reference",
            composition.array_type(p["adapter"]))


def selection(index, count, name="H"):
    result = name if index == count - 1 else f"[{name} _]"
    for _ in range(index):
        result = "[_ " + result + "]"
    return result


def header(case, imports):
    model = case["source"]["adapter"]["buffer_model"]
    return ("require import AllCore IntDiv List Ring.\n"
            "from Jasmin require import JWord JModel_x86.\n"
            f"require import {model} PolynomialBlock StridedRemainder "
            "SplitTreeSemantics SourceTreePath.\n"
            + "\n".join(f"require {name}." for name in imports) + "\n"
            "import Ring.IntID.\n\n")


def adapter_text(case):
    p, stages = case["source"], case["source"]["stages"]
    comp, adapter, data, reference, typ = symbols(case)
    q, depth = p["profile"]["q"], len(stages)
    external = case["external_adapter"]
    imports = [comp]
    if external:
        imports.append(external)
    else:
        imports += [p["adapter"]["instance_stem"] + str(i) for i in range(depth)]
    text = header(case, imports)
    text += f"op observe = {case['observe']}.\n\n"
    d = p["profile"]["leaf_degree"]
    blocks = p["profile"]["n"] // d
    text += f"lemma stride_positive : 0<{d}. proof. done. qed.\n"
    text += f"lemma blocks_positive : 0<{blocks}. proof. done. qed.\n"
    text += f"lemma blocks_nonnegative : 0<={blocks}. proof. done. qed.\n"
    # Arithmetic is closed here, before any rich source-trace hypothesis exists.
    # Calling `done` for these holes in a leaf proof triggers costly conversion
    # of every local NTRU coefficient contract; pass these facts explicitly.
    for radix in sorted({stage["radix"] for stage in stages}):
        for side in range(radix):
            text += (f"lemma side_{radix}_{side} : 0<={side}<{radix}. "
                     "proof. done. qed.\n")
    for k in range(blocks):
        text += f"lemma leaf_index_{k} : 0<={k}<{blocks}. proof. done. qed.\n"
    for s in stages:
        i, w, count = s["index"], s["width"], s["count"]
        text += f"lemma half_positive_{i} : 0<{w//d}. proof. done. qed.\n"
        text += f"lemma width_stride_{i} : {w}={d}*{w//d}. proof. done. qed.\n"
        for b in range(count):
            text += f"lemma parent_{i}_{b} : 0<={b}<{count}. proof. done. qed.\n"
        pred = composition.relation(p, s, "ap", "out")
        if external:
            text += f"op root_{i} = {external}.root_{i}.\n"
            text += f"lemma edge_{i} (ap out:{typ}) (b side z:int) :\n"
            text += f"  {pred} => 0<=b<{count} => 0<=side<{s['radix']} =>\n"
            text += f"  root_{i} b side %% {q}=z %% {q} =>\n"
            text += f"  edge_contract {q} {s['radix']} {w} ({s['radix']}*{w}*b)\n"
            text += f"    ({s['radix']}*{w}*b+{w}*side) z (observe ap) (observe out).\n"
            text += f"proof. exact {external}.edge_{i}. qed.\n\n"
        else:
            ns = p["adapter"]["root_namespace"]
            shared = f"{p['adapter']['instance_stem']}{i}.Layer{i}.Shared"
            source_root = f"{ns}.roots ({s['counter']}) b"
            pred = (f"{shared}.stage ap out {w} {count} ({ns}.roots ({s['counter']}))")
            text += (f"op root_{i} (b side:int) = if side=0 then {source_root} "
                f"else -({source_root}).\n")
            text += f"""lemma edge_{i} (ap out:{typ}) (b side z:int) :
  {pred} => 0<=b<{count} => 0<=side<2 => root_{i} b side %% {q}=z %% {q} =>
  edge_contract {q} 2 {w} (2*{w}*b) (2*{w}*b+side*{w}) z (observe ap) (observe out).
proof.
move=> Hstage Hb Hside Hz.
have Hs := binary_side_cases side Hside.
have Hpair : forall j, 0<=j<{w} =>
  observe out (2*{w}*b+j) %% {q} =
    (observe ap (2*{w}*b+j)+({source_root})*observe ap (2*{w}*b+{w}+j)) %% {q} /\\
  observe out (2*{w}*b+{w}+j) %% {q} =
    (observe ap (2*{w}*b+j)-({source_root})*observe ap (2*{w}*b+{w}+j)) %% {q}.
+ move=> j Hj.
  have [_ [_ [Hl Hh]]] := Hstage b Hb j Hj.
  split.
  + have E : observe ap (2*{w}*b+j)+({source_root})*observe ap (2*{w}*b+{w}+j) =
      observe ap (2*{w}*b+j)+observe ap (2*{w}*b+{w}+j)*({source_root}) by ring.
    rewrite E /observe; exact Hl.
  have E : observe ap (2*{w}*b+j)-({source_root})*observe ap (2*{w}*b+{w}+j) =
    observe ap (2*{w}*b+j)-observe ap (2*{w}*b+{w}+j)*({source_root}) by ring.
  rewrite E /observe; exact Hh.
have H := binary_selected_edge {q} {w} (2*{w}*b) ({source_root}) side
  (observe ap) (observe out) Hs Hpair.
apply (edge_root_congr {q} 2 {w} (2*{w}*b) (2*{w}*b+side*{w})
  (root_{i} b side) z (observe ap) (observe out) Hz).
exact H.
qed.

"""
        for b, row in enumerate(s["child_roots"]):
            for side, value in enumerate(row):
                if external and i < 2:
                    source_row = f"{comp}.source_root_row_{i}"
                    row_op = f"{comp}.tree_roots_{i}"
                else:
                    source_row = f"{comp}.source_child_row_{i}"
                    row_op = f"{comp}.tree_children_{i}"
                index = s["radix"] * b + side
                unfolds = f"/root_{i}"
                if external:
                    unfolds += f" /{external}.root_{i}"
                    if i == 0:
                        ns = s["binding"]["namespace"]
                        unfolds += f" /{ns}.generated_root /{ns}.generated_other_root"
                text += f"""lemma root_{i}_{b}_{side} :
  root_{i} {b} {side} %% {q}={value} %% {q}.
proof.
have H := congr1 (fun xs:int list => nth 0 xs {index}) _ _ {source_row}.
by move: H; rewrite /{row_op} {unfolds} /=.
qed.
"""
    norm = p["adapter"].get("normalization")
    total_terms = 3 + depth + (3 if norm else 1)
    for i, s in enumerate(stages):
        pred = composition.relation(
            p, s, f"(nth witness trace {i})", f"(nth witness trace {i+1})"
        )
        # Qualify Layer clone names; these are local source interfaces, not labels.
        if not external:
            pred = pred.replace(
                f"Layer{i}.", f"{p['adapter']['instance_stem']}{i}.Layer{i}."
            )
        text += f"""
lemma trace_stage_{i} (ap out:{typ}) (trace:{typ} list) :
  {comp}.full_relation ap trace out => {pred}.
proof. rewrite /{comp}.full_relation; by move=> {selection(3+i,total_terms)}. qed.
"""
    text += f"""
lemma trace_first (ap out:{typ}) (trace:{typ} list) :
  {comp}.full_relation ap trace out => nth witness trace 0=ap.
proof. rewrite /{comp}.full_relation; by move=> {selection(1,total_terms)}. qed.

lemma final_output_congr (ap out:{typ}) (trace:{typ} list) :
  {comp}.full_relation ap trace out => forall j, 0<=j<{p['profile']['n']} =>
  observe out j %% {q}=observe (nth witness trace {depth}) j %% {q}.
proof.
rewrite /{comp}.full_relation.
"""
    if norm:
        text += f"move=> {selection(3+depth+1,total_terms)} j Hj.\n"
        text += "rewrite /observe; exact (H j Hj).\nqed.\n"
    else:
        text += f"move=> {selection(2,total_terms)} j Hj; by rewrite H.\nqed.\n"
    bound = (composition.output_bound(p, stages[-1], "out") if not norm else
             norm["module"] + ".output_bound out")
    if not external and not norm:
        bound = bound.replace(
            f"Layer{depth-1}.",
            f"{p['adapter']['instance_stem']}{depth-1}.Layer{depth-1}.",
        )
    text += f"\nop final_bound (out:{typ}) = {bound}.\n"
    text += f"lemma trace_bound (ap out:{typ}) (trace:{typ} list) :\n"
    text += f"  {comp}.full_relation ap trace out => final_bound out.\n"
    text += (f"proof. rewrite /{comp}.full_relation /final_bound; by "
        f"move=> {selection(total_terms-1,total_terms)}. qed.\n")
    return text


def path_states(case, k, trace="trace", out="out"):
    edges = case["paths"][k]
    adapter = symbols(case)[1]
    states = [f"slice ({adapter}.observe (nth witness {trace} 0)) 0"]
    for i, edge in enumerate(edges):
        buffer = out if i == len(edges) - 1 else f"(nth witness {trace} {i+1})"
        states.append(f"slice ({adapter}.observe {buffer}) {edge['childbase']}")
    return states


def leaf_text(case, k):
    comp, adapter, data, reference, typ = symbols(case)
    p = case["source"]
    q, n, d = (p["profile"][key] for key in ("q", "n", "leaf_degree"))
    edges = case["paths"][k]
    states = path_states(case, k)
    text = (f"op states_{k} (trace:{typ} list) (out:{typ}) : (int -> "
        "int) list =\n  [") + ";\n   ".join(states) + "].\n"
    instructions = [f"({e['radix']},{e['h']},{e['root']})" for e in edges]
    text += f"""
lemma path_shape_{k} : {data}.path {k} = [{'; '.join(instructions)}].
proof. by rewrite /{data}.path /{data}.leaf_path_{k} /=. qed.

lemma states_first_{k} (trace:{typ} list) (out:{typ}) :
  first_state (states_{k} trace out) = {adapter}.observe (nth witness trace 0).
proof. by rewrite /states_{k} /first_state /slice /=. qed.

lemma states_last_{k} (trace:{typ} list) (out:{typ}) :
  final_state (states_{k} trace out) = slice ({adapter}.observe out) {d*k}.
proof. by rewrite /states_{k} /final_state /=. qed.
"""
    text += f"""
lemma leaf_{k}_trace (ap out:{typ}) (trace:{typ} list) :
  {comp}.full_relation ap trace out =>
  trace_contract {q} {d} ({data}.path {k}) (states_{k} trace out).
proof.
move=> Hrelation.
"""
    for i, e in enumerate(edges):
        radix, width, base, child, root, h, b, side = (
            e[key] for key in (
                "radix", "width", "parentbase", "childbase", "root", "h", "b", "side"
            )
        )
        before, raw = f"(nth witness trace {i})", f"(nth witness trace {i+1})"
        text += f"have E{i} := {adapter}.edge_{i} {before} {raw} {b} {side} {root}\n"
        text += f"  ({adapter}.trace_stage_{i} ap out trace Hrelation)\n"
        text += f"  {adapter}.parent_{i}_{b} {adapter}.side_{radix}_{side}\n"
        text += f"  {adapter}.root_{i}_{b}_{side}.\n"
        after = raw
        if i == len(edges) - 1:
            after = "out"
            text += (f"have Efinal : edge_contract {q} {radix} {width} {base} "
                f"{child} {root}\n")
            text += f"    ({adapter}.observe {before}) ({adapter}.observe out).\n"
            text += (f"+ apply (edge_output_congr {q} {radix} {width} {base} "
                f"{child} {root}\n")
            text += (f"    ({adapter}.observe {before}) ({adapter}.observe "
                f"{raw}) ({adapter}.observe out) E{i}).\n")
            text += "  move=> j Hj.\n"
            text += f"  have Hindex := packed_index {d} {n//d} {k} j\n"
            text += f"    {adapter}.stride_positive {adapter}.blocks_positive\n"
            text += f"    {adapter}.leaf_index_{k} Hj.\n"
            text += (f"  apply ({adapter}.final_output_congr ap out trace "
                "Hrelation); exact Hindex.\n")
        edge_name = "Efinal" if i == len(edges) - 1 else f"E{i}"
        text += (f"have C{i} := edge_to_coefficient_contract {q} {radix} "
            f"{width} {base} {child} {root} {d} {h}\n")
        text += f"  ({adapter}.observe {before}) ({adapter}.observe {after})\n"
        text += (f"  {adapter}.stride_positive {adapter}.half_positive_{i} "
                 f"{adapter}.width_stride_{i} {edge_name}.\n")
    instructions = [f"({e['radix']},{e['h']},{e['root']})" for e in edges]
    text += f"have T{len(edges)} := trace_singleton {q} {d} ({states[-1]}).\n"
    for i in reversed(range(len(edges))):
        tail_path = "[" + "; ".join(instructions[i+1:]) + "]"
        tail_states = "[" + "; ".join(states[i+2:]) + "]"
        text += f"have T{i} := trace_cons_intro {q} {d} {instructions[i]} {tail_path}\n"
        text += f"  ({states[i]}) ({states[i+1]}) {tail_states} C{i} T{i+1}.\n"
    text += (f"move: T0; by rewrite /{data}.path /{data}.leaf_path_{k} "
        f"/states_{k} /=.\nqed.\n")
    offset = d * k
    text += f"""
(* CONTROL: LEAF_COORDINATE_{k} *)
lemma leaf_{k}_refinement (ap out:{typ}) (trace:{typ} list) :
  {comp}.full_relation ap trace out =>
  (forall r, 0<=r<{d} =>
    {adapter}.observe out ({offset}+r) %% {q} =
      {data}.reference ({adapter}.observe ap) {k} r %% {q}) /\\
  exists corrections, forall x,
    eval ({adapter}.observe ap) 0 {n} x =
      (x^{d}-{data}.leaf_value {k})*
        strided_quotient ({adapter}.observe ap) 0 {n//d} {d} ({data}.leaf_value {k}) x+
      eval (slice ({adapter}.observe out) {offset}) 0 {d} x+
        {q}*eval corrections 0 {d} x.
proof.
move=> Hrelation.
have Hp := {reference}.all_paths_valid {k} {adapter}.leaf_index_{k}.
rewrite /{data}.q /{data}.blocks in Hp.
have Ht := leaf_{k}_trace ap out trace Hrelation.
have Hfirst := {adapter}.trace_first ap out trace Hrelation.
have Hfst := states_first_{k} trace out.
rewrite Hfirst in Hfst.
have Hlst := states_last_{k} trace out.
split.
+ move=> r Hr.
  have H := trace_reference {q} {d} ({data}.leaf_value {k}) {n//d} ({data}.path {k})
    (states_{k} trace out) r Hp Ht Hr.
  rewrite Hfst Hlst in H.
  clear Hrelation Hp Ht Hfirst Hfst Hlst.
  move: H; by rewrite /{data}.reference /{data}.q /{data}.d /slice.
have H := trace_remainder_witness {q} {d} ({data}.leaf_value {k}) {n//d}
  ({data}.path {k}) (states_{k} trace out) {adapter}.stride_positive
  {adapter}.blocks_nonnegative Hp Ht.
rewrite Hfst Hlst in H.
exact H.
qed.
"""
    return text


def refinement_claim(case, k):
    _, adapter, data, _, _ = symbols(case)
    p = case["source"]["profile"]
    q, n, d = p["q"], p["n"], p["leaf_degree"]
    return f"""(forall r, 0<=r<{d} => {adapter}.observe out ({d}*{k}+r) %% {q}=
    {data}.reference ({adapter}.observe ap) {k} r %% {q}) /\\
  exists corrections, forall x, eval ({adapter}.observe ap) 0 {n} x =
    (x^{d}-{data}.leaf_value {k})*
      strided_quotient ({adapter}.observe ap) 0 {n//d} {d} ({data}.leaf_value {k}) x+
    eval (slice ({adapter}.observe out) ({d}*{k})) 0 {d} x+
      {q}*eval corrections 0 {d} x"""


def chunk_text(case, start, stop):
    comp, adapter, data, reference, typ = symbols(case)
    text = header(case, [comp, adapter, data, reference])
    text += "\n".join(leaf_text(case, k) for k in range(start, stop))
    text += (f"\nlemma leaves_{start}_{stop}_refinement (ap out:{typ}) "
        f"(trace:{typ} list) (k:int) :\n")
    text += f"  {comp}.full_relation ap trace out => {start}<=k<{stop} =>\n  "
    text += refinement_claim(case, "k")
    text += ".\nproof.\nmove=> Hrelation [Hlower Hupper].\n"
    for k in range(start, stop-1):
        text += f"case (k={k}) => E{k}.\n"
        text += (f"+ rewrite E{k} /=; exact (leaf_{k}_refinement ap out "
            "trace Hrelation).\n")
    text += f"have -> : k={stop-1} by smt().\n"
    text += (f"rewrite /=; exact (leaf_{stop-1}_refinement ap out "
        "trace Hrelation).\nqed.\n")
    return text


def final_text(case, chunks):
    comp, adapter, data, reference, typ = symbols(case)
    p = case["source"]
    q, n, d = (p["profile"][key] for key in ("q", "n", "leaf_degree"))
    count = len(case["paths"])
    text = header(
        case, [comp, adapter, data, reference] + [name[:-3] for _, _, name in chunks]
    )
    text += f"lemma all_leaf_refinements (ap out:{typ}) (trace:{typ} list) (k:int) :\n"
    text += f"  {comp}.full_relation ap trace out => 0<=k<{count} =>\n  "
    text += refinement_claim(case, "k")
    text += ".\nproof.\nmove=> Hrelation [Hlower Hupper].\n"
    for start, stop, name in chunks[:-1]:
        text += f"case (k<{stop}) => H{stop}.\n"
        text += (f"+ apply ({name[:-3]}.leaves_{start}_{stop}_refinement "
            "ap out trace k Hrelation).\n")
        if start == 0:
            text += f"  by rewrite Hlower H{stop}.\n"
        else:
            text += f"  have Hlo : {start}<=k by rewrite lezNgt.\n"
            text += f"  by rewrite Hlo H{stop}.\n"
    start, stop, name = chunks[-1]
    text += (f"apply ({name[:-3]}.leaves_{start}_{stop}_refinement ap "
        "out trace k Hrelation).\n")
    if start == 0:
        text += "by rewrite Hlower Hupper.\n"
    else:
        text += f"have Hlo : {start}<=k by rewrite lezNgt.\n"
        text += "by rewrite Hlo Hupper.\n"
    text += "qed.\n"
    text += f"""
op [opaque] reference_result (ap out:{typ}) =
  forall k r, 0<=k<{count} => 0<=r<{d} =>
    {adapter}.observe out ({d}*k+r) %% {q} =
      {data}.reference ({adapter}.observe ap) k r %% {q}.

op [opaque] remainder_result (ap out:{typ}) =
  forall k, 0<=k<{count} => exists corrections, forall x,
    eval ({adapter}.observe ap) 0 {n} x =
      (x^{d}-{data}.leaf_value k)*
        strided_quotient ({adapter}.observe ap) 0 {n//d} {d} ({data}.leaf_value k) x+
      eval (slice ({adapter}.observe out) ({d}*k)) 0 {d} x+
        {q}*eval corrections 0 {d} x.

lemma full_relation_refinement (ap out:{typ}) (trace:{typ} list) :
  {comp}.full_relation ap trace out =>
  reference_result ap out /\\ remainder_result ap out /\\ {adapter}.final_bound out.
proof.
move=> Hrelation; split.
+ rewrite /reference_result; move=> k r Hk Hr.
  have [H _] := all_leaf_refinements ap out trace k Hrelation Hk.
  exact (H r Hr).
split.
+ rewrite /remainder_result; move=> k Hk.
  have [_ H] := all_leaf_refinements ap out trace k Hrelation Hk.
  exact H.
exact ({adapter}.trace_bound ap out trace Hrelation).
qed.

op [opaque] source_reference_result (ap out:{typ}) =
  (exists trace, {comp}.full_relation ap trace out) /\\
  reference_result ap out /\\ remainder_result ap out /\\ {adapter}.final_bound out.

lemma staged_result_equiv (ap out:{typ}) :
  (exists trace, {comp}.full_relation ap trace out) = source_reference_result ap out.
proof.
rewrite eqboolP iffE /source_reference_result; split.
+ move=> [trace H]; split; first by exists trace.
  exact (full_relation_refinement ap out trace H).
by move=> [H _].
qed.
"""
    a = p["adapter"]
    plain = a["kind"] == "plain_staged_calls"
    args, origin = ("rp0 ap0", "ap0") if plain else ("ap", "ap")
    pre = "rp=rp0 /\\ ap=ap0" if plain else f"{a['source_argument']}=ap"
    bound = (p["stages"][0]["binding"]["input_bound"] if plain else
             f"{a['instance_stem']}0.Layer0.input_bound") + " " + origin
    text += f"""
lemma actual_source_reference_total ({args}:{typ}) :
  {bound} =>
  phoare [{a['source_procedure']} : {pre} ==>
    source_reference_result {origin} res] = 1%r.
proof.
move=> Hinput.
conseq ({comp}.actual_source_staged_total {args} Hinput).
by move=> &hr Harg result; rewrite -staged_result_equiv.
qed.

lemma actual_source_remainder_total ({args}:{typ}) :
  {bound} =>
  phoare [{a['source_procedure']} : {pre} ==>
    remainder_result {origin} res /\\ {adapter}.final_bound res] = 1%r.
proof.
move=> Hinput.
conseq (_ : _ ==> source_reference_result {origin} res : >=1%r).
+ move=> &hr Harg result; rewrite /source_reference_result.
  by move=> [_ [_ H]].
by conseq (actual_source_reference_total {args} Hinput).
qed.
"""
    return text


def render_case(case):
    prefix = "SourceRefinement_" + case["label"]
    outputs = {prefix + "Adapter.ec": adapter_text(case)}
    chunks = []
    for start in range(0, len(case["paths"]), case["chunk_size"]):
        stop = min(start + case["chunk_size"], len(case["paths"]))
        name = f"{prefix}Leaves{start}_{stop}.ec"
        outputs[name] = chunk_text(case, start, stop)
        chunks.append((start, stop, name))
    outputs[prefix + ".ec"] = final_text(case, chunks)
    d = case["source"]["profile"]["leaf_degree"]
    first_chunk = chunks[0][2]
    adapter = symbols(case)[1]
    entry = {"label": case["label"],
             "main_inventory": [prefix + "Adapter.ec"] + [x[2] for x in chunks]
                               + [prefix + ".ec"],
             "final_theory": prefix,
             "final_theorem": "actual_source_reference_total",
             "quotient_theorem": "actual_source_remainder_total",
             "coordinate_probe": {
                 "file": first_chunk, "lemma": "leaf_0_refinement",
                 "old": f"{adapter}.observe out (0+r)",
                 "new": f"{adapter}.observe out ({d}+r)"},
             "stride_probe": None, "normalization_probe": None}
    if d > 1:
        stride_chunk = next(name for start, stop, name in chunks if start <= 1 < stop)
        entry["stride_probe"] = {
            "file": stride_chunk, "lemma": "leaf_1_refinement",
            "old": f"{adapter}.observe out ({d}+r)",
            "new": f"{adapter}.observe out (1+r)"}
    if case["source"]["adapter"].get("normalization"):
        depth = len(case["source"]["stages"])
        entry["normalization_probe"] = {
            "file": prefix + "Adapter.ec", "lemma": "final_output_congr",
            "old": f"observe (nth witness trace {depth}) j",
            "new": f"observe (nth witness trace {depth-1}) j"}
    return outputs, entry



def render_all(cases):
    outputs, entries = {}, []
    for case in cases:
        out, entry = render_case(case)
        require(not set(outputs) & set(out), "duplicate refinement outputs")
        outputs.update(out)
        entries.append(entry)
    manifest = {"schema_version": 1, "cases": entries,
                "main_inventory": sorted(
                    f for e in entries for f in e["main_inventory"]
                ),
                "generated_sha256": {k: hashlib.sha256(v.encode()).hexdigest()
                                     for k, v in sorted(outputs.items())}}
    outputs["manifest.json"] = json.dumps(manifest, indent=2, sort_keys=True) + "\n"
    return outputs


def generate(output=OUTPUT, *, check=False, cases_path=CASES):
    outputs = render_all(load_cases(cases_path))
    output = Path(output)
    if check:
        actual = ({p.name for p in output.iterdir() if p.is_file()}
                  if output.is_dir() else set())
        require(actual == set(outputs), "refinement output inventory differs")
        for name, text in outputs.items():
            require((output / name).read_text() == text,
                    f"stale refinement output: {name}")
    else:
        output.mkdir(parents=True, exist_ok=True)
        for name, text in outputs.items():
            (output / name).write_text(text)
    return outputs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cases", type=Path, default=CASES)
    parser.add_argument("--output-dir", type=Path, default=OUTPUT)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    try:
        outputs = generate(args.output_dir, check=args.check, cases_path=args.cases)
    except (OSError, ValueError, TypeError, KeyError, IndexError) as error:
        print(f"FAIL: {error}")
        return 1
    print(f"PASS: {len(outputs)-1} source-refinement proof files "
          + ("match" if args.check else "generated; formal replay required"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

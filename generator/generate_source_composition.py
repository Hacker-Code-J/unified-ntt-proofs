#!/usr/bin/env python3
"""Generate source-stage composition from split-tree geometry and typed adapters.

Algorithm labels select files only. Control depends on source interface kinds;
no old whole-composition proof text is read or copied. Root agreement is checked
both against pinned local metadata and by fresh EasyCrypt row certificates.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

from split_tree_ir import build_tree, validate_tree

LAB = Path(__file__).resolve().parent
CASES = LAB / "source_composition_cases.json"
OUTPUT = LAB / "generated/source-composition"
IDENT = re.compile(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*\Z")
KINDS = {"int_counter_width", "word_counter_layer", "plain_staged_calls"}
COMMON = {"kind", "buffer_model", "buffer_kind", "word_bits", "q", "n",
          "metadata_path", "metadata_sha256", "view", "source_theory",
          "source_procedure", "source_argument", "source_equivalence"}
STAGE_KEYS = {"kind", "namespace", "procedure", "relation", "input_bound",
              "output_bound", "proof_kind", "correctness", "lossless",
              "input_conversion", "output_conversion"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def ident(value):
    require(isinstance(value, str) and IDENT.fullmatch(value),
            f"invalid source identifier: {value!r}")
    return value


def data_file(relative):
    p = Path(relative)
    require(not p.is_absolute() and ".." not in p.parts and p.suffix == ".json",
            "metadata path must be a relative JSON file")
    return LAB / p


def load_cases(path=CASES):
    document = json.loads(Path(path).read_text())
    require(set(document) == {"schema_version", "cases"}
            and type(document["schema_version"]) is int
            and document["schema_version"] == 1, "invalid adapter schema")
    cases = document["cases"]
    require(isinstance(cases, list) and cases, "empty case inventory")
    labels = [c.get("label") for c in cases]
    require(len(set(labels)) == len(labels), "duplicate output labels")
    for case in cases:
        prepare_case(case)
    return cases


def prepare_case(case):
    require(set(case) == {"label", "profile", "adapter"}, "invalid case fields")
    ident(case["label"])
    require("." not in case["label"], "output label cannot contain a namespace")
    profiles = json.loads((LAB / "split_tree_profiles.json").read_text())
    matches = [p for p in profiles if p["name"] == case["profile"]]
    require(len(matches) == 1, "profile reference must select one frozen profile")
    profile = matches[0]
    tree = build_tree(profile)
    validate_tree(tree)
    a = case["adapter"]
    require(a.get("kind") in KINDS, "unsupported source control interface")
    plain = a["kind"] == "plain_staged_calls"
    extra = ({"separate_input", "stages"} if plain else
             {"instance_stem", "root_namespace", "counter_origin", "normalization"})
    require(set(a) == COMMON | extra, "unknown or missing adapter fields")
    for key in ("buffer_model", "view", "source_theory", "source_procedure",
                "source_argument", "source_equivalence"):
        ident(a[key])
    for key in ("q", "n", "word_bits"):
        require(type(a[key]) is int and a[key] > 0, "invalid numeric source type")
    require((a["q"], a["n"]) == (profile["q"], profile["n"]),
            "source modulus/degree do not match tree")
    require(a["buffer_kind"] in {"bytes", "word_array"}, "invalid buffer type")
    model_size = int(re.search(r"\d+$", a["buffer_model"])[0])
    expected_size = a["n"] if a["buffer_kind"] == "word_array" else (
        a["n"] * a["word_bits"] // 8)
    require(model_size == expected_size, "buffer capacity differs from tree degree")
    path = data_file(a["metadata_path"])
    require(digest(path) == a["metadata_sha256"], "local stage metadata changed")
    meta = json.loads(path.read_text())
    stages = []
    nodes = tree["nodes"]
    for i, radix in enumerate(profile["radices"]):
        parents = tree["levels"][i]
        children = tree["levels"][i + 1]
        width = nodes[children[0]]["degree"]
        require(all(nodes[j]["degree"] == width for j in children),
                "nonuniform stage degree")
        rows = [[nodes[children[b * radix + j]]["value"] for j in range(radix)]
                for b in range(len(parents))]
        stages.append({"index": i, "radix": radix, "width": width,
                       "count": len(parents), "child_roots": rows,
                       "roots": [row[0] for row in rows]})
    if plain:
        require(profile["root_kind"] == "trinomial",
                "separate-input adapter requires an initial trinomial split")
        require(a["separate_input"] is True, "plain mixed view requires separate input")
        require(len(a["stages"]) == len(stages), "source stage inventory differs")
        for s, binding in zip(stages, a["stages"]):
            require(set(binding) == STAGE_KEYS, "invalid stage adapter fields")
            for key, value in binding.items():
                if key not in {"kind", "proof_kind"} and value is not None:
                    ident(value)
            expected_kind = ("initial_prefix" if s["index"] == 0 and
                             profile["root_kind"] == "trinomial" else
                             "ternary_relation" if s["radix"] == 3 else
                             "binary_relation")
            require(binding["kind"] == expected_kind, "stage kind/radix mismatch")
            require(binding["proof_kind"] in {"functional", "total"},
                    "invalid local correctness theorem type")
            s["binding"] = binding
            if expected_kind == "initial_prefix":
                require([meta["initial"]["root"], meta["initial"]["other_root"]]
                        == s["child_roots"][0], "initial root order differs")
            elif expected_kind == "ternary_relation":
                require(meta["ternary"]["output_roots"] ==
                        [r for row in s["child_roots"] for r in row],
                        "ternary root row differs")
            else:
                found = [b for b in meta["binary"] if b["step"] == s["width"]]
                require(len(found) == 1 and found[0]["count"] == s["count"]
                        and found[0]["roots"] == s["roots"],
                        "binary source root row or width differs")
        for left, right in zip(stages, stages[1:]):
            require(left["binding"]["output_bound"] == right["binding"]["input_bound"],
                    "mixed-stage range handoff mismatch")
    else:
        ident(a["instance_stem"])
        ident(a["root_namespace"])
        require(type(a["counter_origin"]) is int, "counter origin must be integer")
        require(len(meta) == len(stages), "layer metadata count differs")
        counter = a["counter_origin"]
        for s, m in zip(stages, meta):
            require(s["radix"] == 2, "layered source adapter needs binary stages")
            require((m["width"], m["count"], m["counter"], m["roots"]) ==
                    (s["width"], s["count"], counter, s["roots"]),
                    "layer geometry/control/root order differs from tree")
            require(m["next_counter"] == counter + s["count"], "bad counter update")
            s.update(counter=counter, next_counter=m["next_counter"],
                     input_limit=m["input_limit"], output_limit=m["output_limit"])
            if a["kind"] == "int_counter_width":
                require(m["next_width"] == s["width"] // 2, "bad width update")
            else:
                require(m["layer"] == len(stages) - 1 - s["index"],
                        "bad descending source layer index")
            instance = LAB / "generated" / f"{a['instance_stem']}{s['index']}.ec"
            text = instance.read_text()
            for field in ("input_limit", "output_limit"):
                values = re.findall(rf"op {field}\s*<-\s*(\d+)", text)
                require(values == [str(m[field])],
                        "local clone bound differs from metadata")
            counter = m["next_counter"]
        for left, right in zip(stages, stages[1:]):
            require(left["output_limit"] == right["input_limit"], "range seam differs")
        norm = a["normalization"]
        if norm is not None:
            require(set(norm) == {"kind", "module"}
                    and norm["kind"] == "coefficient_reduce", "invalid final operation")
            ident(norm["module"])
    view_source = (LAB / "generated" / f"{a['view']}.ec").read_text()
    trace_start = view_source.index("proc full_trace(")
    trace_end = view_source.index("proc full(", trace_start)
    trace_source = view_source[trace_start:trace_end]
    source_calls = re.findall(r"<@\s*([A-Za-z_][A-Za-z_0-9.]*)\s*\(",
                              trace_source)
    normalization_count = 0 if plain else int(a["normalization"] is not None)
    require(len(source_calls) == len(stages) + normalization_count,
            "source view call count/final normalization differs")
    return {"label": case["label"], "profile": profile, "adapter": a,
            "tree": tree, "stages": stages}


def array_type(a):
    prefix = f"W{a['word_bits']}.t " if a["buffer_kind"] == "word_array" else ""
    return prefix + a["buffer_model"] + ".t"


def relation(p, stage, before, after):
    a, i = p["adapter"], stage["index"]
    if a["kind"] != "plain_staged_calls":
        return (f"Layer{i}.Shared.stage {before} {after} {stage['width']} "
                f"{stage['count']} ({a['root_namespace']}.roots ({stage['counter']}))")
    b = stage["binding"]
    result = f"{b['namespace']}.{b['relation']} {before} {after}"
    return result + (f" {stage['width']}" if b["kind"] == "initial_prefix" else "")


def output_bound(p, stage, value):
    if p["adapter"]["kind"] == "plain_staged_calls":
        return stage["binding"]["output_bound"] + " " + value
    return f"Layer{stage['index']}.output_bound {value}"


def root_certificates(p):
    lines = []
    a = p["adapter"]
    for s in p["stages"]:
        i = s["index"]
        values = s["roots"]
        if a["kind"] != "plain_staged_calls":
            indices = "; ".join(map(str, range(s["count"])))
            left = f"map ({a['root_namespace']}.roots ({s['counter']})) [{indices}]"
            proof = "rewrite /tree_roots_%d /=.\n" % i
            proof += "by rewrite " + " ".join(
                f"{a['instance_stem']}{i}.layer{i}_root_{b}" for b in range(s["count"])
            ) + "."
        else:
            b = s["binding"]
            ns = b["namespace"]
            if b["kind"] == "initial_prefix":
                values = s["child_roots"][0]
                left = (f"[{ns}.generated_root %% {a['q']}; "
                        f"{ns}.generated_other_root %% {a['q']}]")
                proof = (f"by rewrite /tree_roots_{i} /{ns}.generated_root "
                         f"/{ns}.generated_other_root /=.")
            elif b["kind"] == "ternary_relation":
                values = [r for row in s["child_roots"] for r in row]
                left = "[" + "; ".join(
                    f"{ns}.generated_radix3_root {j} {k}"
                    for j in range(s["count"]) for k in range(s["radix"])
                ) + "]"
                proof = (f"by rewrite /tree_roots_{i} /{ns}.generated_radix3_root "
                         f"/{ns}.generated_radix3_exp /=.")
            else:
                left = ns + ".generated_roots"
                proof = f"by rewrite /tree_roots_{i} /{ns}.generated_roots."
        row = "; ".join(map(str, values))
        lines.append(f"op tree_roots_{i} : int list = [{row}].\n"
                     f"lemma source_root_row_{i} : {left} = tree_roots_{i}.\n"
                     f"proof.\n{proof}\nqed.\n")
        if s["radix"] == 2 and not (a["kind"] == "plain_staged_calls"
                                    and s["binding"]["kind"] == "initial_prefix"):
            all_values = [r for pair in s["child_roots"] for r in pair]
            source_terms = []
            for j in range(s["count"]):
                value = (f"{a['root_namespace']}.roots ({s['counter']}) {j}"
                         if a["kind"] != "plain_staged_calls" else
                         f"nth 0 {s['binding']['namespace']}.generated_roots {j}")
                source_terms += [f"({value}) %% {a['q']}",
                                 f"(-({value})) %% {a['q']}"]
            children = "; ".join(map(str, all_values))
            source_row = "; ".join(source_terms)
            unfolding = (" ".join(f"{a['instance_stem']}{i}.layer{i}_root_{j}"
                                 for j in range(s["count"]))
                         if a["kind"] != "plain_staged_calls" else
                         f"/{s['binding']['namespace']}.generated_roots")
            lines.append(f"op tree_children_{i} : int list = [{children}].\n"
                         f"lemma source_child_row_{i} :\n"
                         f"  [{source_row}] = tree_children_{i}.\n"
                         f"proof. by rewrite /tree_children_{i} {unfolding} /=. qed.\n")
    return "\n".join(lines)


def local_call_wrappers(p):
    a, stages = p["adapter"], p["stages"]
    if a["kind"] != "plain_staged_calls":
        return "\n".join(
            f"(* CONTROL: HANDOFF_{i} *)\n"
            f"lemma bound_seam_{i} (a:{array_type(a)}) :\n"
            f"  Layer{i}.output_bound a => Layer{i+1}.input_bound a.\nproof.\n"
            f"by rewrite /Layer{i}.output_bound /Layer{i}.output_before\n"
            f"  /Layer{i}.bounded /Layer{i+1}.input_bound.\nqed.\n"
            for i in range(len(stages) - 1)
        )
    chunks = []
    for s in stages:
        i, b = s["index"], s["binding"]
        first = b["kind"] == "initial_prefix"
        args = "rp0 ap0" if first else "ap0"
        pre = "rp=rp0 /\\ ap=ap0" if first else "rp=ap0"
        rel = relation(p, s, "ap0", "res")
        conversion = (f"have Hlocal := {b['input_conversion']} ap0 Hi.\n"
                      if b["input_conversion"] else "")
        hypothesis = "Hlocal" if b["input_conversion"] else "Hi"
        applied = f"({b['correctness']} {args} {hypothesis})"
        if b["proof_kind"] == "total":
            core = (f"have H : hoare [{b['procedure']} : {pre} ==> {rel}].\n"
                    f"+ by conseq {applied}.\nconseq H => />;\n")
        else:
            core = f"conseq {applied} => />;\n"
        chunks.append(f"""(* CONTROL: HANDOFF_{i} *)
lemma source_stage_call_{i} ({args}:{array_type(a)}) :
  hoare [{b['procedure']} :
    {pre} /\\ {b['input_bound']} ap0 ==>
    {rel} /\\ {b['output_bound']} res].
proof.
case ({b['input_bound']} ap0) => Hi; last by exfalso => /#.
{conversion}{core}smt({b['output_conversion']}).
qed.
""")
    return "\n".join(chunks)


def controls(p, stage, result=False):
    kind = p["adapter"]["kind"]
    if kind == "plain_staged_calls":
        return []
    counter = stage["next_counter"]
    value = str(counter) if kind == "int_counter_width" else f"W64.of_int ({counter})"
    conditions = [f"{'res.`3' if result else 'counter'}={value}"]
    if kind == "int_counter_width":
        conditions.append(f"{'res.`4' if result else 'width'}={stage['width']//2}")
    return conditions


def render_prepared(p):
    a, stages = p["adapter"], p["stages"]
    plain = a["kind"] == "plain_staged_calls"
    norm = None if plain else a["normalization"]
    nstage = len(stages)
    final_index = nstage + bool(norm)
    typ, view = array_type(a), a["view"]
    args = "rp0 ap0" if plain else "ap"
    origin = "ap0" if plain else "ap"
    pre = "rp=rp0 /\\ ap=ap0" if plain else "rp=ap"
    source_pre = pre if plain else f"{a['source_argument']}=ap"
    input_bound = stages[0]["binding"]["input_bound"] if plain else "Layer0.input_bound"
    bound = f"{input_bound} {origin}"
    imports = {a["buffer_model"], view}
    if plain:
        for s in stages:
            b = s["binding"]
            imports.update(x.split(".")[0] for x in
                           (b["input_conversion"], b["output_conversion"]) if x)
            imports.update((b["namespace"], b["procedure"].split(".")[0],
                            b["input_bound"].split(".")[0],
                            b["output_bound"].split(".")[0],
                            b["lossless"].split(".")[0]))
    else:
        imports.update(f"{a['instance_stem']}{i}" for i in range(nstage))
        if norm:
            imports.add(norm["module"])
    text = ("(* Common tree-driven source composition. Source equivalence and local\n"
            "   stage contracts are replayed support; no old whole correctness "
            "premise. *)\n"
            "require import AllCore IntDiv List.\n"
            "from Jasmin require import JWord JModel_x86.\n")
    text += "\n".join(
        'require ' + ('import ' if not plain or m in {a['buffer_model'], view}
                      else '') + m + '.'
        for m in sorted(imports)
    )
    text += f"\nrequire {a['source_theory']}.\n\n"
    text += root_certificates(p) + "\n" + local_call_wrappers(p) + "\n"
    terms = [f"size trace = {final_index+1}", "nth witness trace 0 = ap",
             f"nth witness trace {final_index} = out"]
    terms.extend(relation(p, s, f"(nth witness trace {s['index']})",
                          f"(nth witness trace {s['index']+1})") for s in stages)
    if norm:
        terms += [output_bound(p, stages[-1], f"(nth witness trace {nstage})"),
                  f"{norm['module']}.normalized (nth witness trace {nstage}) out",
                  f"{norm['module']}.output_bound out"]
    else:
        terms.append(output_bound(p, stages[-1], "out"))
    text += (f"(* CONTROL: POST_TRACE_LENGTH *)\n"
             f"op full_relation (ap:{typ}) (trace:{typ} list) (out:{typ}) : bool =\n  "
             + " /\\\n  ".join(terms) + ".\n\n")
    post = f"full_relation {origin} res.`1 res.`2"
    if controls(p, stages[-1], True):
        post += " /\\ " + " /\\ ".join(controls(p, stages[-1], True))
    text += (f"lemma full_functional ({args}:{typ}) :\n  {bound} =>\n"
             f"  hoare [{view}.full_trace : {pre} ==> {post}].\n"
             "proof.\nmove=> Hinput; proc.\n")
    for i, s in enumerate(stages):
        before = "ap0" if plain and i == 0 else f"a{i}"
        call = f"source_stage_call_{i}" if plain else f"layer{i}_layer_call"
        last = i == nstage - 1 and not norm
        if not last:
            invariant = ["ap=ap0" if plain else "a0=ap"]
            invariant.extend(relation(p, prev,
                                     "ap0" if plain and j == 0 else f"a{j}",
                                     f"a{j+1}") for j, prev in enumerate(stages[:i+1]))
            invariant += [output_bound(p, s, f"a{i+1}"), f"rp=a{i+1}"]
            invariant += controls(p, s)
            first_sequence = (2 if plain else
                              5 if a["kind"] == "int_counter_width" else 4)
            sequence = first_sequence if i == 0 else 2
            text += f"seq {sequence} : (" + " /\\\n  ".join(invariant) + ").\n"
            if i == 0:
                initial_call = (f"{call} rp0 ap0" if plain else
                                "layer0_layer_functional ap Hinput")
                text += f"+ wp; call ({initial_call}); auto => />.\n"
            else:
                text += f"+ wp; ecall ({call} {before}); skip => />.\n"
        else:
            text += f"ecall ({call} {before}).\nskip => />.\n"
            if plain:
                text += "smt().\n"
    if norm:
        text += f"ecall ({norm['module']}.reduce_functional a{nstage}).\nskip => />.\n"
    text += "qed.\n\n"
    if plain:
        termination = "full_lossless"
        text += f"lemma full_lossless : islossless {view}.full_trace.\nproof.\nproc.\n"
        for i, s in enumerate(reversed(stages)):
            text += ("" if i == 0 else "wp; ") + f"call {s['binding']['lossless']}.\n"
        text += "auto.\nqed.\n"
    else:
        termination = "full_control_total"
        text += (f"lemma full_control_total :\n  phoare [{view}.full_trace : true ==> "
                 + " /\\ ".join(controls(p, stages[-1], True))
                 + "] = 1%r.\nproof.\nproc.\n")
        if norm:
            text += f"call {norm['module']}.reduce_lossless.\nwp.\n"
        for s in reversed(stages):
            i, width, count, counter = (
                s[k] for k in ("index", "width", "count", "counter")
            )
            params = f"{width} {count} ({counter}) _ _"
            if a["kind"] == "word_counter_layer":
                params = f"{nstage-1-i} {width} {count} ({counter}) _ _ _ _ _ _"
            text += f"call (Layer{i}.layer_control_total {params}).\nwp.\n"
        text += "auto => />.\nqed.\n"
    text += (f"lemma full_total ({args}:{typ}) :\n  {bound} =>\n"
             f"  phoare [{view}.full_trace : {pre} ==> {post}] = 1%r.\n"
             f"proof.\nmove=> Hinput.\nby conseq {termination} "
             f"(full_functional {args} Hinput).\nqed.\n")
    for total in (False, True):
        keyword, suffix, applied = ("phoare", " = 1%r", "full_total") if total else (
            "hoare", "", "full_functional")
        name = "full_result_total" if total else "full_result_functional"
        text += (f"\nlemma {name} ({args}:{typ}) :\n  {bound} =>\n"
                 f"  {keyword} [{view}.full : {pre} ==>\n"
                 f"    exists trace, full_relation {origin} trace res]{suffix}.\n"
                 f"proof.\nmove=> Hinput; proc.\ncall ({applied} {args} Hinput).\n")
        text += ("skip => &hr [Hrp Hap]; split; first by split.\n" if plain else
                 "skip => &hr Hrp; split; first exact Hrp.\n")
        text += "move=> _ result " + ("Hrel" if plain else "[Hrel _]") + ".\n"
        text += "by exists result.`1.\nqed.\n"
    text += (f"\nlemma actual_source_staged_total ({args}:{typ}) :\n  {bound} =>\n"
             f"  phoare [{a['source_procedure']} : {source_pre} ==>\n"
             f"    exists trace, full_relation {origin} trace res] = 1%r.\n"
             f"proof.\nmove=> Hinput.\nconseq "
             f"{a['source_theory']}.{a['source_equivalence']}\n"
             f"  (full_result_total {args} Hinput) => />.\n"
             + ("move=> &m _.\nby exists (rp{m}, ap{m}).\n"
                if plain else "by exists ap.\n")
             + "qed.\n")
    return text


def render_case(case):
    p = prepare_case(case)
    plan = {"label": p["label"], "profile": p["profile"],
            "adapter_kind": p["adapter"]["kind"], "stages": p["stages"],
            "root_certificates": "fresh source_root_row_i lemmas in generated main",
            "scope": ("source staged semantics plus root-row agreement; "
                      "no polynomial bridge")}
    prefix = f"SourceComposition_{p['label']}"
    return {prefix + ".ec": render_prepared(p),
            prefix + ".plan.json": json.dumps(plan, indent=2, sort_keys=True) + "\n"}


def render_all(cases):
    outputs = {}
    for case in cases:
        for name, text in render_case(case).items():
            require(name not in outputs, "duplicate output filename")
            outputs[name] = text
    manifest = {
        "schema_version": 1,
        "main_inventory": sorted(name for name in outputs if name.endswith(".ec")),
        "generated_sha256": {name: hashlib.sha256(text.encode()).hexdigest()
                             for name, text in sorted(outputs.items())},
        "scope": "fresh staged source semantics and full child-root agreement",
    }
    outputs["manifest.json"] = json.dumps(manifest, indent=2, sort_keys=True) + "\n"
    return outputs


def generate(output=OUTPUT, *, check=False, cases_path=CASES):
    outputs = render_all(load_cases(cases_path))
    output = Path(output)
    if check:
        actual = ({p.name for p in output.iterdir() if p.is_file()}
                  if output.is_dir() else set())
        require(actual == set(outputs), "generated file inventory differs")
        for name, text in outputs.items():
            require((output / name).read_text() == text,
                    f"stale generated file: {name}")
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
    except (OSError, ValueError, KeyError, TypeError, IndexError) as error:
        print(f"FAIL: {error}")
        return 1
    count = sum(name.endswith(".ec") for name in outputs)
    print(f"PASS: {count} tree-driven source composition mains "
          + ("match" if args.check else "generated; formal replay required"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

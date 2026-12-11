#!/usr/bin/env python3
"""Emit checked split-tree IR and algebraic reference certificates from data.

Names affect file identifiers only. The generated reference operates on
coefficient functions and does not claim to be a native source program.
Every generated EasyCrypt file is declared in manifest.json for main-file
replay; --check compares bytes without creating or rewriting any output.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

from split_tree_ir import build_tree, validate_tree

LAB = Path(__file__).resolve().parent
PROFILES = LAB / "split_tree_profiles.json"
OUTPUT_DIR = LAB / "generated" / "split-tree"
CHUNK_SIZE = 32
CORE_FILES = (
    "split_tree_ir.py", "generate_split_tree.py",
    "theories/PolynomialBlock.ec", "theories/QuadraticRemainder.ec",
    "theories/StridedRemainder.ec", "theories/SplitTreeSemantics.ec",
    "theories/SplitTreeFactors.ec",
)


def encoded_json(value):
    return json.dumps(value, indent=2, sort_keys=True, ensure_ascii=True) + "\n"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def identifier(name):
    """Readable identifiers with a digest fallback for arbitrary JSON names."""
    if re.fullmatch(r"[A-Za-z][A-Za-z0-9_]{0,63}", name):
        return "SplitTree_" + name
    return "SplitTree_Label_" + digest(name.encode("utf-8"))[:24]


def instructions(tree, leaf_index):
    validate_tree(tree)
    return _instructions(tree, leaf_index)


def _instructions(tree, leaf_index):
    d = tree["profile"]["leaf_degree"]
    nodes = tree["nodes"]
    path = tree["leaf_paths"][leaf_index]
    return [(nodes[parent]["degree"] // nodes[child]["degree"],
             nodes[child]["degree"] // d, nodes[child]["value"])
            for parent, child in zip(path, path[1:])]


def execute_reference(tree, coefficients):
    """Independent branch execution, flattened in the tree's leaf order.

    This executable model mirrors collapse/execute, not a direct remainder
    formula. Tests compare it with polynomial long division independently.
    """
    validate_tree(tree)
    profile = tree["profile"]
    n, q, d = (profile[key] for key in ("n", "q", "leaf_degree"))
    if (type(coefficients) is not list or len(coefficients) != n
            or any(type(value) is not int for value in coefficients)):
        raise ValueError("coefficients must be a length-n integer array")
    result = []
    for path in tree["leaf_paths"]:
        current = list(coefficients)
        for parent_id, child_id in zip(path, path[1:]):
            parent, child = tree["nodes"][parent_id], tree["nodes"][child_id]
            width, root = child["degree"], child["value"]
            arity = parent["degree"] // width
            current = [sum(pow(root, block, q) * current[j + block * width]
                           for block in range(arity)) % q for j in range(width)]
        result.extend(value % q for value in current[:d])
    return result


def _header(imports):
    return ("(* Generated algebraic reference certificate; "
            "no source-program claim. *)\n"
            "require import AllCore IntDiv List Ring.\n"
            + "".join(f"require import {name}.\n" for name in imports) + "\n")


def _ec_list(values):
    return "[" + "; ".join(str(value) for value in values) + "]"


def render_data(tree, stem):
    profile = tree["profile"]
    q, n, d = (profile[key] for key in ("q", "n", "leaf_degree"))
    count = len(tree["leaves"])
    text = [_header(["SplitTreeSemantics"]),
            f"op q : int = {q}.\nop n : int = {n}.\nop d : int = {d}.\n",
            f"op blocks : int = {n // d}.\nop leaf_count : int = {count}.\n"]
    for k in range(count):
        path = [f"({arity},{half},{root})"
                for arity, half, root in _instructions(tree, k)]
        text.append(f"op leaf_path_{k} : instruction list = {_ec_list(path)}.\n")
    values = [tree["nodes"][leaf]["value"] for leaf in tree["leaves"]]
    text.extend([
        "\nop [opaque] leaf_value (k:int) : int =\n  nth 0 "
        + _ec_list(values) + " k.\n",
        "op [opaque] path (k:int) : instruction list =\n  nth [] "
        + _ec_list(f"leaf_path_{k}" for k in range(count)) + " k.\n",
        "op reference (a:int -> int) (k residue:int) : int =\n"
        "  execute q d a (path k) residue.\n",
    ])
    return "".join(text)


def render_paths(tree, stem, start, stop):
    text = [_header(["SplitTreeSemantics", stem + "Data"])]
    for k in range(start, stop):
        text.append(f"""lemma leaf_{k}_path_valid :
  path_valid q (leaf_value {k}) blocks (path {k}).
proof.
by rewrite /q /leaf_value /blocks /path /leaf_path_{k} /=; simplify.
qed.

""")
    text.append(f"""lemma paths_{start}_{stop}_valid (k:int) :
  {start}<=k<{stop} => path_valid q (leaf_value k) blocks (path k).
proof.
move=> Hk.
""")
    for k in range(start, stop - 1):
        text.append(f"case (k={k}) => E{k}.\n"
                    f"+ by rewrite E{k}; exact leaf_{k}_path_valid.\n")
    text.append(f"have -> : k={stop - 1} by smt().\n"
                f"exact leaf_{stop - 1}_path_valid.\nqed.\n")
    return "".join(text)


def render_reference(tree, stem, chunks):
    imports = ["PolynomialBlock", "StridedRemainder", "SplitTreeSemantics",
               stem + "Data"] + [name[:-3] for name in chunks]
    text = [_header(imports), """lemma all_paths_valid (k:int) :
  0<=k<leaf_count => path_valid q (leaf_value k) blocks (path k).
proof.
rewrite /leaf_count => Hk.
"""]
    count = len(tree["leaves"])
    for start in range(0, count, CHUNK_SIZE):
        stop = min(start + CHUNK_SIZE, count)
        if stop < count:
            text.append(f"case (k<{stop}) => H{stop}.\n"
                        f"+ apply (paths_{start}_{stop}_valid k); smt().\n")
        else:
            text.append(f"apply (paths_{start}_{stop}_valid k); smt().\n")
    text.append("""qed.

lemma reference_component (a:int -> int) (k residue:int) :
  0<=k<leaf_count => 0<=residue<d =>
  reference a k residue %% q =
    component_eval a 0 blocks d residue (leaf_value k) %% q.
proof.
move=> Hk Hr; rewrite /reference.
exact (execute_component q d (leaf_value k) blocks (path k) a residue
  (all_paths_valid k Hk) Hr).
qed.

lemma reference_remainder_witness (a:int -> int) (k:int) :
  0<=k<leaf_count =>
  exists corrections, forall x,
    eval a 0 n x =
      (x^d-leaf_value k)*strided_quotient a 0 blocks d (leaf_value k) x+
        eval (fun residue => reference a k residue) 0 d x+
          q*eval corrections 0 d x.
proof.
move=> Hk.
have Hsize : n=d*blocks by rewrite /n /d /blocks.
rewrite Hsize /reference.
apply (execute_remainder_witness q d (leaf_value k) blocks (path k) a).
+ by rewrite /d.
+ by rewrite /blocks.
exact (all_paths_valid k Hk).
qed.
""")
    return "".join(text)


def render_factors(tree, stem, parent_ids):
    """Every factor premise states a complete coefficient identity modulo q."""
    q = tree["profile"]["q"]
    text = [_header(["SplitTreeFactors"])]
    children = {}
    for edge in tree["edges"]:
        children.setdefault(edge["parent"], []).append(tree["nodes"][edge["child"]])
    for parent_id in parent_ids:
        node = tree["nodes"][parent_id]
        descendants = children[parent_id]
        h = descendants[0]["degree"]
        values = [child["value"] for child in descendants]
        # The root is X^n+1; q-1 is its stored modular constant, not -1 as
        # an integer. Passing -1 here preserves the literal root polynomial.
        a = -1 if parent_id == 0 and node["kind"] == "binomial" else node["value"]
        if node["kind"] == "trinomial":
            lhs = f"x^{node['degree']}-x^{h}+1"
            lemma = "trinomial_factor_mod"
            args = f"{q} {h} {values[0]} {values[1]} x"
        elif len(descendants) == 2:
            lhs = f"x^{node['degree']}" + ("+1" if a == -1 else f"-{a}")
            lemma = "binary_factor_mod"
            args = f"{q} {h} ({a}) {values[0]} {values[1]} x"
        else:
            lhs = f"x^{node['degree']}" + ("+1" if a == -1 else f"-{a}")
            lemma = "ternary_factor_mod"
            args = f"{q} {h} ({a}) " + " ".join(map(str, values)) + " x"
        rhs = "*".join(f"(x^{h}-{value})" for value in values)
        text.append(f"""lemma node_{parent_id}_factor (x:int) :
  ({lhs}) %% {q} = ({rhs}) %% {q}.
proof.
have H := {lemma} {args}.
by apply H; simplify.
qed.

""")
    return "".join(text)


def _node_polynomial(node):
    if node["kind"] == "trinomial":
        return f"x^{node['degree']}-x^{node['degree'] // 2}+1"
    if node["id"] == 0:
        return f"x^{node['degree']}+1"
    return f"x^{node['degree']}-{node['value']}"


def render_product(tree, stem, factor_chunks):
    """Compose every local factor proof along the actual ordered IR graph."""
    q = tree["profile"]["q"]
    children = {}
    for edge in tree["edges"]:
        children.setdefault(edge["parent"], []).append(edge["child"])
    text = [_header(["PolynomialBlock"] + [name[:-3] for name in factor_chunks])]
    for node in reversed(tree["nodes"]):
        node_id = node["id"]
        descendants = children.get(node_id, [])
        # A no-split root remains a canonical binomial leaf in the IR;
        # its literal input polynomial is normalized separately below.
        leaf_poly = f"x^{node['degree']}-{node['value']}"
        expression = ("*".join(f"(subtree_{child} x)" for child in descendants)
                      if descendants else leaf_poly)
        text.append(f"op [opaque] subtree_{node_id} (x:int) : int =\n"
                    f"  {expression}.\n")
    text.append("\n")
    for node in reversed(tree["nodes"]):
        node_id = node["id"]
        descendants = children.get(node_id, [])
        polynomial = _node_polynomial(node)
        text.append(f"lemma subtree_{node_id}_correct (x:int) :\n"
                    f"  subtree_{node_id} x %% {q} = ({polynomial}) %% {q}.\n"
                    "proof.\n")
        if not descendants:
            if node_id == 0:
                text.append(f"have E : x^{node['degree']}-{q - 1} = "
                            f"(x^{node['degree']}+1)-{q} by ring.\n"
                            f"by rewrite /subtree_0 E -modzBm modzz /= modz_mod.\n")
            else:
                text.append(f"by rewrite /subtree_{node_id}.\n")
        else:
            text.append(f"rewrite /subtree_{node_id} (node_{node_id}_factor x).\n")
            first = descendants[0]
            lhs = f"subtree_{first} x"
            rhs = _node_polynomial(tree["nodes"][first])
            proof = f"(subtree_{first}_correct x)"
            for child in descendants[1:]:
                child_lhs = f"subtree_{child} x"
                child_rhs = _node_polynomial(tree["nodes"][child])
                proof = (f"(mod_mul_eq ({lhs}) ({child_lhs}) ({rhs}) "
                         f"({child_rhs}) {q} {proof} (subtree_{child}_correct x))")
                lhs, rhs = f"({lhs})*({child_lhs})", f"({rhs})*({child_rhs})"
            text.append(f"exact {proof}.\n")
        text.append("qed.\n\n")
    root_poly = _node_polynomial(tree["nodes"][0])
    text.append(f"""op input_polynomial (x:int) : int = {root_poly}.
op leaf_factor_product (x:int) : int = subtree_0 x.

lemma whole_tree_factorization (x:int) :
  leaf_factor_product x %% {q} = input_polynomial x %% {q}.
proof. exact (subtree_0_correct x). qed.
""")
    return "".join(text)


def render_tree(tree):
    """Render a supplied checked IR; malformed trees cannot bypass validation."""
    validate_tree(tree)
    stem = identifier(tree["profile"]["name"])
    outputs = {stem + ".ir.json": encoded_json(tree),
               stem + "Data.ec": render_data(tree, stem)}
    path_chunks = []
    for start in range(0, len(tree["leaves"]), CHUNK_SIZE):
        stop = min(start + CHUNK_SIZE, len(tree["leaves"]))
        name = f"{stem}Paths{start}_{stop}.ec"
        outputs[name] = render_paths(tree, stem, start, stop)
        path_chunks.append(name)
    parent_ids = sorted({edge["parent"] for edge in tree["edges"]})
    factor_chunks = []
    for start in range(0, len(parent_ids), CHUNK_SIZE):
        ids = parent_ids[start:start + CHUNK_SIZE]
        name = f"{stem}Factors{start}_{start + len(ids)}.ec"
        outputs[name] = render_factors(tree, stem, ids)
        factor_chunks.append(name)
    outputs[stem + "Product.ec"] = render_product(tree, stem, factor_chunks)
    outputs[stem + "Reference.ec"] = render_reference(tree, stem, path_chunks)
    return outputs


def render_all(profiles):
    if type(profiles) is not list or not profiles:
        raise ValueError("profiles must be a nonempty array")
    trees = [build_tree(profile) for profile in profiles]
    stems = [identifier(tree["profile"]["name"]) for tree in trees]
    if len(set(stems)) != len(stems):
        raise ValueError("profile identifiers must be unique")
    outputs, records = {}, []
    for stem, tree in zip(stems, trees):
        rendered = render_tree(tree)
        outputs.update(rendered)
        records.append({
            "name": tree["profile"]["name"], "identifier": stem,
            "ir": stem + ".ir.json", "data": stem + "Data.ec",
            "reference": stem + "Reference.ec",
            "product": stem + "Product.ec",
            "nodes": len(tree["nodes"]), "edges": len(tree["edges"]),
            "levels": len(tree["levels"]), "leaves": len(tree["leaves"]),
            "leaf_degree": tree["profile"]["leaf_degree"],
            "factor_certificates": len(tree["nodes"]) - len(tree["leaves"]),
            "path_certificates": len(tree["leaves"]),
            "main_inventory": sorted(name for name in rendered if name.endswith(".ec")),
        })
    manifest = {
        "schema_version": 1,
        "scope": ("algebraic split-tree reference; "
                  "no native source equivalence or CRT claim"),
        "profiles": records,
        "source_sha256": {name: digest((LAB / name).read_bytes())
                          for name in CORE_FILES},
        "main_inventory": sorted(name for name in outputs if name.endswith(".ec")),
        "generated_sha256": {name: digest(content.encode("utf-8"))
                             for name, content in sorted(outputs.items())},
    }
    outputs["manifest.json"] = encoded_json(manifest)
    return outputs


def generate(profiles, output_dir=OUTPUT_DIR, *, check=False):
    outputs = render_all(profiles)
    output_dir = Path(output_dir)
    stale = [name for name, content in outputs.items()
             if not (output_dir / name).is_file()
             or (output_dir / name).read_bytes() != content.encode("utf-8")]
    expected = set(outputs)
    unexpected = (sorted(path.name for path in output_dir.iterdir()
                         if path.is_file() and path.name not in expected)
                  if output_dir.is_dir() else [])
    if check:
        if stale or unexpected:
            raise ValueError("generated outputs are missing/stale or unexpected: "
                             + ", ".join(stale + unexpected))
    else:
        # Do not silently delete unknown files. The dedicated directory must
        # be clean when changing a generation's profile inventory.
        if unexpected:
            raise ValueError("unexpected output files: " + ", ".join(unexpected))
        output_dir.mkdir(parents=True, exist_ok=True)
        for name, content in outputs.items():
            (output_dir / name).write_text(content, encoding="utf-8")
    return outputs


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profiles", type=Path, default=PROFILES)
    parser.add_argument("--output-dir", type=Path, default=OUTPUT_DIR)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args(argv)
    try:
        profiles = json.loads(args.profiles.read_text(encoding="utf-8"))
        outputs = generate(profiles, args.output_dir, check=args.check)
    except (OSError, ValueError) as error:
        print(f"split-tree generation failed: {error}", file=sys.stderr)
        return 1
    action = "Checked" if args.check else "Generated"
    print(f"{action} {len(outputs)} split-tree artifacts")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

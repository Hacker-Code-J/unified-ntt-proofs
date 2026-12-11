"""Checked exponent-form polynomial split trees over integers modulo q.

Profiles supply the generator, exponent period, and ordered radix schedule;
this module neither discovers roots nor dispatches on profile names. A node
represents X^degree-value, except for the optional trinomial root
X^n-X^(n/2)+1. Offsets describe contiguous output component windows.

Resource limits are part of schema version 1: n <= 8192, at most 16383 nodes,
16 split levels, order <= 65536, 256-bit arithmetic inputs, and 128-character
names. These bounds limit untrusted descriptors before tree allocation or
modular powers.
The supplied order is checked as the exact multiplicative order.
No primality, CRT invertibility, or source-program correctness is asserted.
"""

from copy import deepcopy

SCHEMA_VERSION = 1
MAX_N = 8192
MAX_NODES = 16383
MAX_LEVELS = 16
MAX_ORDER = 65536
MAX_INTEGER_BITS = 256
MAX_NAME_LENGTH = 128

PROFILE_KEYS = frozenset({
    "schema_version", "name", "q", "n", "leaf_degree", "generator", "order",
    "root_kind", "radices",
})
TREE_KEYS = frozenset({
    "schema_version", "profile", "nodes", "edges", "levels", "leaves",
    "leaf_paths",
})
NODE_KEYS = frozenset({
    "id", "level", "degree", "exponent", "value", "offset", "parent",
    "child_index", "kind",
})
EDGE_KEYS = frozenset({"parent", "child", "child_index"})


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _keys(value, expected, where):
    _require(type(value) is dict, f"{where} must be an object")
    _require(value.keys() == expected, f"{where} has incorrect schema keys")


def _integer(value, where, minimum=0, maximum=None):
    _require(type(value) is int, f"{where} must be an integer, not bool")
    _require(value >= minimum, f"{where} is below {minimum}")
    _require(value.bit_length() <= MAX_INTEGER_BITS,
             f"{where} exceeds the integer resource limit")
    if maximum is not None:
        _require(value <= maximum, f"{where} exceeds {maximum}")


def _list(value, where, length):
    _require(type(value) is list, f"{where} must be an array")
    _require(len(value) == length, f"{where} has incorrect length")


def _prime_divisors(value):
    """Bounded trial division; called only for order <= MAX_ORDER."""
    divisors, prime = [], 2
    while prime * prime <= value:
        if value % prime == 0:
            divisors.append(prime)
            while value % prime == 0:
                value //= prime
        prime += 1
    if value > 1:
        divisors.append(value)
    return divisors


def _factor_identity(values, parent_value, q, special=False):
    """Check every non-leading coefficient, even when q is composite."""
    if len(values) == 2:
        a, b = values
        expected_sum = 1 if special else 0
        expected_product = 1 if special else -parent_value % q
        _require((a + b) % q == expected_sum % q
                 and a * b % q == expected_product % q,
                 "binary coefficient factor identity failed")
    else:
        _require(len(values) == 3 and not special,
                 "unsupported coefficient factor identity")
        a, b, c = values
        _require((a + b + c) % q == 0
                 and (a * b + a * c + b * c) % q == 0
                 and a * b * c % q == parent_value,
                 "ternary coefficient factor identity failed")


def profile_validate(profile):
    """Return a detached valid profile; raise ValueError on any violation.

    Validation includes the whole scalar exponent schedule and all local
    polynomial coefficient identities, without constructing a tree IR.
    """
    _keys(profile, PROFILE_KEYS, "profile")
    _integer(profile["schema_version"], "profile.schema_version", 1, 1)
    _require(type(profile["name"]) is str
             and 0 < len(profile["name"]) <= MAX_NAME_LENGTH,
             "profile.name must be a nonempty bounded string")
    for field, minimum in (("q", 2), ("n", 1), ("leaf_degree", 1),
                           ("generator", 1), ("order", 1)):
        _integer(profile[field], f"profile.{field}", minimum)
    q, n, degree, g, order = (profile[k] for k in
                              ("q", "n", "leaf_degree", "generator", "order"))
    _require(n <= MAX_N, "profile.n exceeds the resource limit")
    _require(order <= MAX_ORDER, "profile.order exceeds the resource limit")
    _require(degree <= n and n % degree == 0,
             "leaf_degree must divide n")
    _require(g < q, "generator must be in [1,q)")
    _require(type(profile["root_kind"]) is str
             and profile["root_kind"] in ("negacyclic", "trinomial"),
             "unsupported root_kind")
    radices = profile["radices"]
    _require(type(radices) is list and len(radices) <= MAX_LEVELS,
             "radices must be an array within the level resource limit")
    current_degree, count, total = n, 1, 1
    for radix in radices:
        _integer(radix, "radix", 2, 3)
        _require(current_degree % radix == 0,
                 "radix does not exactly divide the current degree")
        current_degree //= radix
        count *= radix
        total += count
        _require(total <= MAX_NODES, "tree exceeds the node resource limit")
    _require(current_degree == degree,
             "radix schedule does not end at leaf_degree")
    _require(pow(g, order, q) == 1, "generator does not have the supplied period")
    _require(all(pow(g, order // p, q) != 1 for p in _prime_divisors(order)),
             "supplied order is not the exact multiplicative order")
    special_root = profile["root_kind"] == "trinomial"
    if special_root:
        _require(n % 2 == 0 and order % 6 == 0,
                 "trinomial requires even n and order divisible by six")
        _require(bool(radices) and radices[0] == 2,
                 "trinomial requires an initial binary split")
        exponents = [None]
    else:
        _require(order % 2 == 0 and pow(g, order // 2, q) == q - 1,
                 "negacyclic root requires an even order and g^(order/2)=-1")
        exponents = [order // 2]
    for level, radix in enumerate(radices):
        next_exponents = []
        for exponent in exponents:
            special = special_root and level == 0
            if special:
                children = [order // 6, 5 * order // 6]
                parent_value = None
            else:
                numerators = [exponent + j * order for j in range(radix)]
                _require(all(x % radix == 0 for x in numerators),
                         "child exponent division is not exact")
                children = [x // radix for x in numerators]
                parent_value = pow(g, exponent, q)
            _factor_identity([pow(g, e, q) for e in children], parent_value,
                             q, special)
            next_exponents.extend(children)
        exponents = next_exponents
    return deepcopy(profile)


def build_tree(profile):
    """Build canonical breadth-first nodes and ordered root-to-leaf paths."""
    profile = profile_validate(profile)
    q, n, g, order = (profile[k] for k in ("q", "n", "generator", "order"))
    special = profile["root_kind"] == "trinomial"
    root_exp = None if special else order // 2
    nodes = [{"id": 0, "level": 0, "degree": n, "exponent": root_exp,
              "value": None if special else pow(g, root_exp, q), "offset": 0,
              "parent": None, "child_index": None,
              "kind": "trinomial" if special else "binomial"}]
    edges, levels, paths = [], [[0]], {0: [0]}
    for level, radix in enumerate(profile["radices"]):
        next_level = []
        for parent_id in levels[-1]:
            parent = nodes[parent_id]
            child_degree = parent["degree"] // radix
            for j in range(radix):
                exponent = ((order // 6 if j == 0 else 5 * order // 6)
                            if parent["kind"] == "trinomial"
                            else (parent["exponent"] + j * order) // radix)
                child_id = len(nodes)
                nodes.append({
                    "id": child_id, "level": level + 1,
                    "degree": child_degree, "exponent": exponent,
                    "value": pow(g, exponent, q),
                    "offset": parent["offset"] + j * child_degree,
                    "parent": parent_id, "child_index": j, "kind": "binomial",
                })
                edges.append({"parent": parent_id, "child": child_id,
                              "child_index": j})
                next_level.append(child_id)
                paths[child_id] = paths[parent_id] + [child_id]
        levels.append(next_level)
    tree = {"schema_version": SCHEMA_VERSION, "profile": profile,
            "nodes": nodes, "edges": edges, "levels": levels,
            "leaves": list(levels[-1]),
            "leaf_paths": [paths[node_id] for node_id in levels[-1]]}
    validate_tree(tree)
    return tree


def validate_tree(tree):
    """Independently check an untrusted IR; return None or raise ValueError.

    The checker never calls build_tree or compares against a regenerated IR.
    It validates supplied nodes, edge endpoints, ordered levels, partitions,
    exponents, modular values, factor coefficients, leaves, and complete paths.
    """
    _keys(tree, TREE_KEYS, "tree")
    _integer(tree["schema_version"], "tree.schema_version", 1, 1)
    profile = profile_validate(tree["profile"])
    q, n, g, order, leaf_degree = (profile[k] for k in
                                   ("q", "n", "generator", "order", "leaf_degree"))
    radices = profile["radices"]
    counts, degrees = [1], [n]
    for radix in radices:
        counts.append(counts[-1] * radix)
        degrees.append(degrees[-1] // radix)
    total = sum(counts)
    nodes, edges, levels = (tree[k] for k in ("nodes", "edges", "levels"))
    _list(nodes, "nodes", total)
    _list(edges, "edges", total - 1)
    _list(levels, "levels", len(counts))
    _list(tree["leaves"], "leaves", n // leaf_degree)
    _list(tree["leaf_paths"], "leaf_paths", n // leaf_degree)
    start = 0
    for level, count in enumerate(counts):
        _list(levels[level], f"level {level}", count)
        for position, node_id in enumerate(levels[level]):
            _integer(node_id, "level node ID", 0, total - 1)
            _require(node_id == start + position, "level ordering or node ID changed")
            node = nodes[node_id]
            _keys(node, NODE_KEYS, f"node {node_id}")
            for field in ("id", "level", "degree", "offset"):
                _integer(node[field], f"node.{field}")
            _require(node["id"] == node_id and node["level"] == level,
                     "node ID or level changed")
            _require(node["degree"] == degrees[level]
                     and node["offset"] == position * degrees[level],
                     "node degree or contiguous layout changed")
            _require(type(node["kind"]) is str, "node kind must be a string")
            if node_id == 0:
                _require(node["parent"] is None and node["child_index"] is None,
                         "root must not have a parent or child index")
                if profile["root_kind"] == "trinomial":
                    _require(node["kind"] == "trinomial"
                             and node["exponent"] is None and node["value"] is None,
                             "trinomial root representation changed")
                    continue
                _require(type(node["exponent"]) is int
                         and node["exponent"] == order // 2,
                         "negacyclic root exponent changed")
            else:
                _integer(node["parent"], "node.parent", 0, node_id - 1)
                _integer(node["child_index"], "node.child_index", 0, 2)
            _require(node["kind"] == "binomial", "non-trinomial node must be binomial")
            _integer(node["exponent"], "node.exponent", 0, order - 1)
            _integer(node["value"], "node.value", 0, q - 1)
            _require(node["value"] == pow(g, node["exponent"], q),
                     "node value does not match its exponent")
        start += count
    edge_index = 0
    for level, radix in enumerate(radices):
        for position, parent_id in enumerate(levels[level]):
            parent = nodes[parent_id]
            children = []
            for j in range(radix):
                child_id = levels[level + 1][position * radix + j]
                child = nodes[child_id]
                edge = edges[edge_index]
                _keys(edge, EDGE_KEYS, "edge")
                for field in EDGE_KEYS:
                    _integer(edge[field], f"edge.{field}")
                _require(edge == {"parent": parent_id, "child": child_id,
                                  "child_index": j},
                         "edge endpoints or ordering changed")
                _require(child["parent"] == parent_id and child["child_index"] == j,
                         "parent link or child ordering changed")
                _require(child["offset"] == parent["offset"] + j * child["degree"],
                         "child window does not partition parent")
                if parent["kind"] == "trinomial":
                    _require(6 * child["exponent"] == (1 + 4 * j) * order,
                             "trinomial child exponent changed")
                else:
                    _require(radix * child["exponent"]
                             == parent["exponent"] + j * order,
                             "child exponent relation changed")
                    _require(pow(child["value"], radix, q) == parent["value"],
                             "child power relation failed")
                children.append(child["value"])
                edge_index += 1
            _factor_identity(children, parent["value"], q,
                             parent["kind"] == "trinomial")
    for position, leaf_id in enumerate(tree["leaves"]):
        _integer(leaf_id, "leaf ID", 0, total - 1)
        _require(leaf_id == levels[-1][position], "leaf order or membership changed")
        path = tree["leaf_paths"][position]
        _list(path, "leaf path", len(counts))
        for level, node_id in enumerate(path):
            _integer(node_id, "path node ID", 0, total - 1)
            _require(nodes[node_id]["level"] == level, "path level changed")
            if level == 0:
                _require(node_id == 0, "path must start at root")
            else:
                _require(nodes[node_id]["parent"] == path[level - 1],
                         "path has a missing edge")
        _require(path[-1] == leaf_id, "path does not end at its leaf")

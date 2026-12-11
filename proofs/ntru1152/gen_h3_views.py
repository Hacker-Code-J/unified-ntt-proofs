#!/usr/bin/env python3
"""M22 H3: verification views cut unchanged from context/H3Target.ec: H3Fwd.stage1
(the stage-1 loop of _poly_ntt) and H3Inv.ifinal (the final loop of _poly_invntt)."""
from pathlib import Path
here = Path(__file__).resolve().parent
L = (here / "context/H3Target.ec").read_text().split("\n")
def proc(name):
    s = next(i for i, l in enumerate(L) if l.startswith(f"  proc {name} "))
    e = next(i for i in range(s, len(L)) if L[i] == "  }")
    return L[s:e + 1]
def fix(lines): return "\n".join(l.replace("<@ __", "<@ H3Target.M.__") for l in lines)
ntt = proc("_poly_ntt"); inv = proc("_poly_invntt")
decl_n = [l for l in ntt if l.strip().startswith("var ")]
body_n = [l for l in ntt[1:-1] if not l.strip().startswith("var ")]
cut = next(i for i, l in enumerate(body_n) if "_fwd_r3_layer_" in l)
decl_i = [l for l in inv if l.strip().startswith("var ")]
body_i = [l for l in inv[1:-1] if not l.strip().startswith("var ")]
fs = next(i for i, l in enumerate(body_i) if l.strip() == "i <- (W64.of_int 0);")
fe = next(i for i, l in enumerate(body_i) if l.strip() == "return rp;")
fwd = f"""(* M22 H3: verification view of stage 1 of the extracted _poly_ntt (cut unchanged). *)
require import AllCore IntDiv.
from Jasmin require import JWord JModel_x86.
require import BArray576 BArray2304 H3Target.

module H3Fwd = {{
  proc stage1(rp:BArray2304.t) : BArray2304.t * W64.t * BArray576.t = {{
{chr(10).join(decl_n)}
{fix(body_n[:cut])}
    return (rp, k, zetasp);
  }}
}}.
"""
inv_ = f"""(* M22 H3: verification view of the final stage of the extracted _poly_invntt (cut unchanged). *)
require import AllCore IntDiv.
from Jasmin require import JWord JModel_x86.
require import BArray576 BArray2304 H3Target.

module H3Inv = {{
  proc ifinal(rp:BArray2304.t) : BArray2304.t = {{
{chr(10).join(decl_i)}
{fix(body_i[fs:fe])}
    return rp;
  }}
}}.
"""
(here / "proofs/H3ForwardView.ec").write_text(fwd)
(here / "proofs/H3InverseView.ec").write_text(inv_)
print("ok")

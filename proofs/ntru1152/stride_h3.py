#!/usr/bin/env python3
"""M22 H3 stride port (3 -> 4) of stride-dependent M21 H2 files. Rules are ordered and
distinguish the component stride (3 -> 4) from the radix (3, kept). Regenerates the forward-chain and forward-residue modules."""
import re
from pathlib import Path
here = Path(__file__).resolve().parent
H2 = here.parent / "ntru864/proofs"
NAMES = ["H2Arithmetic", "H2Common", "H2ForwardStage1", "H2ForwardRadix3", "H2ForwardRadix2", "H2ForwardResidue",
         "H2ForwardChain", "H2ForwardFull", "H2InverseRadix2", "H2InverseRadix3", "H2InverseFinal", "H2InverseFull",
         "H2ZdecBridge", "H2TableBridge", "H2VirtualForward", "H2InverseCerts", "H2InversePolynomial",
         "H2Basemul", "H2ProductIntegers", "H2ProductCore", "H2ForwardView", "H2InverseView", "H2UCommon"]
def names(t):
    for n in NAMES: t = re.sub(r"\b" + n + r"\b", "H3" + n[2:], t)
    t = re.sub(r"\bH2Target\b", "H3Target", t); t = re.sub(r"\bBArray1728\b", "BArray2304", t)
    t = re.sub(r"\bH2Fwd\b", "H3Fwd", t); t = re.sub(r"\bH2Inv\b", "H3Inv", t)
    t = re.sub(r"\bTrinomialResidue3\b", "TrinomialResidue1152", t)
    return t
def stride(t):
    rules = [("2 * 3 * (s %/ 3)", "2 * 4 * (s %/ 4)"), ("have E3 : 3 * (s %/ 3) = s", "have E3 : 4 * (s %/ 4) = s"),
             ("s %/ 3", "s %/ 4"), ("(s %/ 4) 3 rt g r", "(s %/ 4) 4 rt g r"), ("(s %/ 4) 3\n", "(s %/ 4) 4\n"), (" 144 3 rt g r", " 144 4 rt g r"), ("s %% 3 = 0", "s %% 4 = 0"), ("0 <= r < 3", "0 <= r < 4"),
             (") 3 r g", ") 4 r g"), ("3 * i + r", "4 * i + r"), ("3 * k + r", "4 * k + r"),
             ("0 + 3 * 144 +", "0 + 4 * 144 +"), (" 288 3 r ", " 288 4 r "), (" 144 3 r ", " 144 4 r ")]
    for a, b in rules: t = t.replace(a, b)
    t = re.sub(r"\b864\b", "1152", t); t = re.sub(r"\b432\b", "576", t)
    return t
if __name__ == "__main__":
    for f in ("H2ForwardChain.ec", "H2ForwardResidue.ec"):
        src = H2 / f
        out = here / "proofs" / Path(f).name.replace("H2", "H3")
        out.write_text(stride(names(src.read_text())).replace("(* M21 H2", "(* M22 H3 (stride port of M21 H2)"))
        print(out.relative_to(here))

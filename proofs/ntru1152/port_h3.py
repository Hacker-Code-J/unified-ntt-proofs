#!/usr/bin/env python3
"""M22 H3 mechanical port: files produced from M21 H2 files by fixed textual rules
(names H2->H3 for ported files, theory H2Target->H3Target, BArray1728->BArray2304,
N 864->1152, N/2 432->576). Regenerates twelve modules of the 1152 proof."""
import re
from pathlib import Path
here = Path(__file__).resolve().parent
H2 = here.parent / "ntru864"
PORTED = ["H2Arithmetic", "H2Common", "H2ForwardStage1", "H2ForwardRadix3", "H2ForwardRadix2",
          "H2InverseRadix2", "H2InverseRadix3", "H2InverseFinal", "H2ZdecBridge", "H2TableBridge",
          "H2InverseCerts", "H2UCommon"]
SRC = {n: (H2 / "proofs" / (n + ".ec")) for n in PORTED}
SRC["H2ZdecBridge"] = H2 / "proofs/generated/H2ZdecBridge.ec"
SRC["H2TableBridge"] = H2 / "proofs/generated/H2TableBridge.ec"
SRC["H2UCommon"] = H2 / "proofs/u/H2UCommon.ec"
def port(text):
    for n in PORTED + ["H2ForwardView", "H2InverseView"]:
        text = re.sub(r"\b" + n + r"\b", "H3" + n[2:], text)
    text = re.sub(r"\bH2Target\b", "H3Target", text)
    text = re.sub(r"\bBArray1728\b", "BArray2304", text)
    text = re.sub(r"\bH2Fwd\b", "H3Fwd", text)
    text = re.sub(r"\bH2Inv\b", "H3Inv", text)
    text = re.sub(r"\b864\b", "1152", text)
    text = re.sub(r"\b432\b", "576", text)
    text = text.replace("(* M21 H2", "(* M22 H3 (ported by port_h3.py from M21 H2)")
    return text
for n in PORTED:
    out = here / ("proofs/generated" if n in ("H2ZdecBridge", "H2TableBridge") else ("proofs/u" if n == "H2UCommon" else "proofs")) / ("H3" + n[2:] + ".ec")
    out.write_text(port(SRC[n].read_text()))
    print(out.relative_to(here))

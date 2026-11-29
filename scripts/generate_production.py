"""Generate a same-input baseline and half-coverage variant of the production certificate."""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import re


PINNED_GEN_SHA256 = "448abc0a1b852d12cc5e8b8cd31be6d56e868160cc3642e931c74624e73f9d16"
START = '/-- Syntax of `#engine_certify cfNNN`'
END = "/-! ### Development commands -/"
CHECKER_MODULE = "FourColorInsight.HalfCoverage"

ORIGINAL_FINAL = """  liftCoreM <| addThm (dn "final") (mkEqTrue finalLhs)
    (viaChunks finalLhs (mkAppN (mkConst ``checkFinalB) #[rE, sE, dpHE, cnvCE, cpcE, Hn])
      (mkAppN (mkConst ``checkFinal_eq_checkFinalB)
        #[sE, cnvCE, mkConst cnvOKN, rE, dpHE, cpcE, Hn]))"""
CANDIDATE_FINAL = """  let finalProof ← if useHalfCoverage then do
    let (proof, _) ← liftTermElabM <| applyByName ``FourColorInsight.checkFinal_of_checkFinalHalfB
      [(`s, sE), (`cnv, cnvCE), (`hOK, mkConst cnvOKN), (`r, rE), (`h, dpHE), (`cpc, cpcE),
       (`H, Hn), (`hSpec, mkConst cnvSpecN), (`hRing, mkConst (dn "rc")), (`hcheck, reflTrue)] sideProof
    pure proof
  else
    pure (viaChunks finalLhs
      (mkAppN (mkConst ``checkFinalB) #[rE, sE, dpHE, cnvCE, cpcE, Hn])
      (mkAppN (mkConst ``checkFinal_eq_checkFinalB)
        #[sE, cnvCE, mkConst cnvOKN, rE, dpHE, cpcE, Hn]))
  liftCoreM <| addThm (dn "final") (mkEqTrue finalLhs) finalProof"""

ORIGINAL_VERBOSE = """  if verbose then
    logInfo m!"{cfName}: native {tNative} ms; kernel (ms): {" ".intercalate times.toList}" """
CANDIDATE_VERBOSE = """  if verbose then
    let finalMode := if useHalfCoverage then "half" else "full"
    logInfo m!"{cfName}: final coverage mode {finalMode}"
    logInfo m!"{cfName}: native {tNative} ms; kernel (ms): {" ".intercalate times.toList}" """


def read_source(path):
    return path.read_bytes().replace(b"\r\n", b"\n").decode("utf-8")


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"expected a single occurrence of {old[:80]!r}")
    return text.replace(old, new, 1)


def render_generator(source, checker_module):
    digest = sha256(source.encode("utf-8")).hexdigest()
    if digest != PINNED_GEN_SHA256:
        raise ValueError(f"normalized production generator SHA-256 mismatch: {digest}")
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)+", checker_module):
        raise ValueError(f"invalid Lean checker module: {checker_module!r}")

    start = source.index(START)
    end = source.index(END, start)
    license_header, _ = source.split("\nimport Lean\n", 1)
    body = source[start:end]
    body = body.replace("#engine_certify", "#engine_certify_with_final")
    body = replace_once(body, "(name := engineCertify)", "(name := engineCertifyWithFinal)")
    body = replace_once(body, "@[command_elab engineCertify]", "@[command_elab engineCertifyWithFinal]")
    body = replace_once(body, "def elabEngineCertify :", "def elabEngineCertifyWithFinal :")
    body = replace_once(
        body, "  let opts ← getOptions",
        "  let opts ← getOptions\n  let useHalfCoverage := engine.gen.halfCoverage.get opts",
    )
    body = replace_once(body, ORIGINAL_FINAL, CANDIDATE_FINAL)
    body = replace_once(body, ORIGINAL_VERBOSE.rstrip(), CANDIDATE_VERBOSE.rstrip())
    return (
        f"{license_header}\n"
        "/- Generated from pinned FourColor/Engine/Gen.lean by generate_production.py. -/\n"
        "import FourColor.Engine.Gen\n"
        f"import {checker_module}\n\n"
        "open Lean Elab Command Meta\n\n"
        "/-- Select the half-coverage proof for the final production certificate check. -/\n"
        "register_option engine.gen.halfCoverage : Bool := {\n"
        "  defValue := false\n"
        '  descr := "use the certified half-coverage final check"\n'
        "}\n\n"
        "namespace FourColorInsight\n\n"
        "open FourColor FourColor.Engine FourColor.Engine.Gen\n\n"
        f"{body.rstrip()}\n\nend FourColorInsight\n"
    )


def render_fixture(source_path, source):
    config = source_path.stem
    if not re.fullmatch(r"Cf[0-9]{3}", config):
        raise ValueError("expected the pinned CfNNN.lean production wrapper")
    command = rf"(?m)^#engine_certify {config.lower()}(?: \(rounds := [1-9][0-9]*\))?$"
    matching = re.findall(command, source)
    if len(matching) != 1:
        raise ValueError(f"expected exactly one production command for {config}")
    source = replace_once(
        source, "import FourColor.CfReducible\n",
        "import FourColor.CfReducible\nimport FourColorInsight.ProductionGenerator\n",
    )
    return replace_once(
        source, matching[0], matching[0].replace("#engine_certify", "#engine_certify_with_final")
    )


def main():
    parser = ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    generator = commands.add_parser("generator")
    generator.add_argument("--checker-module", default=CHECKER_MODULE)
    fixture = commands.add_parser("fixture")
    for command in (generator, fixture):
        command.add_argument("source", type=Path)
        command.add_argument("output", type=Path)

    args = parser.parse_args()
    try:
        if args.source.resolve() == args.output.resolve():
            raise ValueError("input and output must be distinct")
        source = read_source(args.source)
        if args.command == "generator":
            result = render_generator(source, args.checker_module)
        else:
            result = render_fixture(args.source, source)
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_bytes(result.encode("utf-8"))
    except (OSError, ValueError) as error:
        parser.exit(1, f"{parser.prog}: {error}\n")


if __name__ == "__main__":
    main()

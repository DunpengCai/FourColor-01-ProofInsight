# Source origin

FourColorStudy publication commit aef0979891997ebd3be6a6b8de81eba5ae83a4e5 matches all 837 Lean and Lake inputs of the local baseline by SHA-256. The original local Git directory has an unborn main branch. This project uses Barish upstream 20fa34599f5189dd569d96dd22f306c94ab1c446 from the checked source archive. Its LICENSE and NOTICE are under upstream/fourcolor.

The Lean toolchain is v4.35.0-rc2 and Mathlib is pinned at 065356127b1dc0016f66b7283ce0ce2c4055aa55.

## Production certificate sources

The exact upstream files for the selected configuration fixtures are listed by path and SHA-256 in `reports/production-vendor-scope.json`. The shared configuration module supplies input data. The three fixture wrappers select configurations 001, 009 and 511. The standalone project builds these certificates from their input data and production command. The complete reducibility aggregate, complete unavoidability proof, and global four-colour endpoints are outside the import and proof scope.

`scripts/generate_production.py` reproduces the certificate command from the pinned `FourColor/Engine/Gen.lean` source, keeping the upstream header and validating its hash. The positive-grade orbit arithmetic in `HalfCoverage.lean` is based on the pinned packed layout and the helpers in `FourColor/Engine/KempeStep.lean`.

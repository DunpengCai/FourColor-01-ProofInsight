# Related work

Robertson, Sanders, Seymour and Thomas use boundary colourings of rings to test configurations in [The Four-Colour Theorem](https://thomas.math.gatech.edu/PAP/fc.pdf). Gonthier's formalization and the [pinned Lean port](https://github.com/RBarish-UTokyo/FourColorTheorem-Lean4/tree/20fa34599f5189dd569d96dd22f306c94ab1c446) use cyclic edge differences and normalization. FourColor.Hypermap.RingTrace is an image of a face colouring under FourColor.trace, rather than a list of vertex colours. FourColor.Hypermap.CReducible additionally uses the contract and Kempe-closure conditions.

Mathlib's Equiv.Perm.exists_extending_pair extends matching finite injections to a permutation, used here on the range of one assignment rather than on an assumed fully used palette.

# Picard-group-of-non-reduced-curves-over-P1
MAGMA code for the calculation of the Picard group of non-reduced curves over P1.
I developed this code to add to the theoretical work of my doctorate thesis (not yet handed in). This is more of a proof-of-concept, and not a clean implementation, but it algorithmically verifies the theoretical work of my thesis. In particular, it only works with unreduced powers of elliptic curves. Also, it is a bit messy.
The files
- helper_intrinsics.m
- fractions_intrinsic.m
- Basis_of_kernel.m
- Coefficient_rings.m
- Curve_over_P1.m
- MordellWeilGroup.m
- H1_Isomorphism.m
- Reduction.m
- NewMethods.m
- TestForText.m

have to be attached to MAGMA for this to work.

TestExecute.m contains code that can be used to generate examples, and these examples are in the thesis. SimpleExample.m contains code to explicitly calculate a small example, and in particular show the in-between-steps, and output LaTeX code. Some typos were later fixed in the finished version.

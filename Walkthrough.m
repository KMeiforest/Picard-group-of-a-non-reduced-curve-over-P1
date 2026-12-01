// This file contains a walkthrough through a small example

// First, we create the reduced curve
k := GF(17); // The base field

a := k!9; b := k!13;
// The reduced elliptic curve is given by the equation y^2 = x^3 + ax + b with these coefficients

n := 2; // We create the n-th unreduced power of the reduced elliptic curve
// Note: If you do calculations with higher powers, you might want to run
// SetAssertions(0);
// since the code has a lot as assertions, which slow down execution

H1I := CreateH1Isomorphism(k, a, b, n);
// Calculates a container object, that contains the information
// of the epimorphism Pic(X) -> Pic(Xred) and the kernel
 
// Let's look at some information stored

H1I`EC; // The reduced curve (custom object)
H1I`EC`G; // The Picard group of the reduced curve
H1I`EC`GeneratorNotRefined; // The generators of Pic(Xred) in different representations
H1I`LiftedGeneratorsPicRedNotRefined; // The preimages of the previous generators under Pic(X) -> Pic(Xred) in cohomology representation
// Each generator has it's own open cover
H1I`LiftedGeneratorsPicRed; // Here they are given over a common refinement
// Note: The elements in cohomology representation are shown in abbreviated form. To get the full element, run
FullPrint(H1I`LiftedGeneratorsPicRedNotRefined[1]);
// This tends to be quite lengthy

H1I`BasisKernel; // A k-basis of the kernel of Pic(X) -> Pic(Xred) on cohomology representation

H1I`KernelEpimorphismModuli; // Basically, the torsion factors of the Picard group of the reduced curve.
// This has the following effect:
// H1I`LiftedGeneratorsPicRed[i]^H1I`KernelEpimorphismModuli[i] is in the kernel of Pic(X) -> Pic(Xred), and has therefore coordinates with respect to the basis
// These are these coordinates:
H1I`KernelEpimorphismCoordinates;

DisplayPic(H1I); // This displays the structure of 

// We have an epimorphism k^8 x Z^2 -> Pic(X)
// (lambda, mu) |-> sum lambda[i] * H1I`BasisKernel[i] + sum mu[j] * H1I`LiftedGeneratorsPicRed (written multiplcatively, these exact definition cannon be calculated by my code)
// By my thesis, (-H1I`KernelEpimorphismCoordinates[1], (19,0)) is a Z-Basis of the kernel
// Therefore Pic(X) \cong k^8 x Z^2 / (-H1I`KernelEpimorphismCoordinates[1], (19,0))


// Let's take a "random" element of k^8 x Z^2
SetSeed(3348);
lambda_gen := [Random(k) : _ in [1..#H1I`BasisKernel]];
mu_gen := [Random([-5..5]) : _ in [1..#H1I`LiftedGeneratorsPicRed]];
lambda_gen;
mu_gen;

// Let's take the image under the epimorphism k^8 x Z^2 -> Pic(X)
a := MapToC1(H1I, lambda_gen, mu_gen);

// Let's change the representation of a by some "random" derivative. This does not change the class of a, only the representation. In particular, the new a has the same coordinates as the original.
bb := RandomC0Element(a`Parent);
a := a*CDerivative(bb);

// We can calculate a preimage of a under the epimorphism k^8 x Z^2 -> Pic(X)
lambda, mu := CoordinatesH1(H1I, a);
lambda; lambda_gen;
mu; mu_gen;
// We can see: the coordinates are not the same!
// Since Pic(X) \cong k^8 x Z^2 / (-H1I`KernelEpimorphismCoordinates[1], (19,0)), they only have to be the same modulo (-H1I`KernelEpimorphismCoordinates[1], (19,0))
// There is a function that can check that:
DifferenceInKernelEpimorphism(H1I, lambda, mu, lambda_gen, mu_gen);
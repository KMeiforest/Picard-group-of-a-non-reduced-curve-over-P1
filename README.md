# Picard-group-of-non-reduced-curves-over-P1
MAGMA code for the calculation of the Picard group of non-reduced curves over P1.
I developed this code to add to the theoretical work of my doctorate thesis (not yet handed in). This is more of a proof-of-concept, and not a clean implementation, but it algorithmically verifies the theoretical work of my thesis. In particular, it only works with unreduced powers of elliptic curves. Also, it is a bit messy.

Put the .magmarc-file into your home-directory, and replace <Path> by the actual path to this project. Then the source-files are atteched to magma, and my added methods are avialable. If you already have a .magmarc-file, rename it temporarily, and only use the provided .magmarc-file to avoid conflicts.

Walkthrough.m contains a commented example use can use to familiarise yourself with the functionality of this project.
TestExecute.m contains code that can be used to generate examples, and these examples are in the thesis. SimpleExample.m contains code to explicitly calculate a small example, and in particular show the in-between-steps, and output LaTeX code. Some typos were later fixed in the finished version and are not fixed here.

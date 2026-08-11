// Note that this is not deterministic, since magma does not choose the generators
// of the Mordell Weil group deterministically

SetAssertions(0);
k := GF(7);
n := 2;
a := 0; b := 4;

SetSeed(123237);

text := "";

time H1I := CreateH1Isomorphism(k, k!a, k!b, n : NewMethod := true);

H1I`EC`G;
EC := H1I`EC;

// EC`Generators;

// a := EC`Generators[1]`CohomElt;
// a;
// LatexCChainElt(EC`Generators[2]`CohomElt);

text := "\\section{A small example}

We discuss a simple, small example in detail.

We choose $\\k = \\F_7$. We then choose the reduced elliptic curve $\\Xr$ to be given by $y^2 = x^3 + 4$. \\magma then tells us that $\\Pic(\\Xr)$ is isomorphic to $\\Z / 3 \\Z \\times \\Z$, so we have a nice, simple example.

To keep things simple, we choose $n = 2$, i.e. the non-reduced curve $X$ is the second unreduced power of the elliptic curve given by $y^2 = x^3 + 4$.
";

I1str := LatexIdeal(EC`GeneratorNotRefined[1]);
I2str := LatexIdeal(EC`GeneratorNotRefined[2]);

text *:= "\\magma calculates the generators $$I_1 = "*I1str*", \\quad I_2 = "*I2str*"$$ of $\\Pic(\\Xr)$ in ideal representation. ";


text *:= "We then turn these generators into Cartier divisors $D_1, D_2$. Remember that a Cartier divisor $D$ is given by $D = [(U_i, x_i)_i]$ for $i$ in some index set. We store the $U_i$ via their  generator in $S_0$ or $S_\\inf$, see \\cref{rem:representations_of_open_covers_curve_over_P1}. We write these data into a table, and we split $x_i$ into its numerator and denominator. $D_1,D_2$ then look like this:
";

text *:= LatexCartierDivisor(EC`GeneratorNotRefined[1]`CatDiv : Caption:="$D_1$") * "\n\n";
text *:= LatexCartierDivisor(EC`GeneratorNotRefined[2]`CatDiv : Caption:="$D_2$");


text *:= "

We then turn the Cartier divisors $D_1,D_2$ into cohomology elements $a_1,a_2$, with $a_i \\in C_1^1(\\SU_i, \\SOXr^*)$. Then $\\SC := ([\\ba_1],[\\ba_2])$ is a generating system of $H^1(X,\\SOXr^*)$. For the cohomology elements, we first write down the open cover $\\SU_i$ in the notation of \\cref{rem:representations_of_open_covers_curve_over_P1}. We then, for every $U \\in \\SU$, write down the the corresponding element $a_{i,t} \\in \\SOXr^*(U)$, again broken up in numerator and denominator. $a_1,a_2$ now look like this:

";
// text *:= "We then get the following generators $a_i \\in C_1^1(\\SU_i, \\SOXr^*)$, such that $([\\ba_1],[\\ba_2])$ is a generating system of $H^1(X,\\SOXr^*)$:";

text *:= LatexCChainElt(H1I`EC`GeneratorNotRefined[1]`CohomElt : Caption:= "$a_1$", label:="tab_a_simp_ex");
text *:= LatexCChainElt(H1I`EC`GeneratorNotRefined[2]`CohomElt : Caption:= "$a_2$");

text *:= "We now lift these $a_1,a_2$ to elements $b_1,b_2$ of $C_1^1(\\SU_i,\\SOX^*)$. These are represented by the following data:";

text *:= LatexCChainElt(H1I`LiftedGeneratorsPicRedNotRefined[1] : Caption:= "$b_1$");
text *:= LatexCChainElt(H1I`LiftedGeneratorsPicRedNotRefined[2] : Caption:= "$b_2$");

tabelle_basis := "\n\nNext, we calculate a basis $\\SB$ of $H^1(X,\\SNX)$. Similar to \\cref{sub:H1_free}, we calculate representatives in $C_0^1(\\SS,\\SNX) \\subset A_\\zi$. We get the following elements:
\\begin{table}[H]
\\begin{center}
\\caption{Representatives of a $\\k$-basis of $H^1(X,\\SNX)$}
\\begin{tabular}{c}
Basis Element\\\\ 
\\hline
";
for b in H1I`BasisKernel do
    tabelle_basis *:= "$"*PolyToLatex(StandardRep(b)[1]`Element[[-1,1]]`Numerator)*"$ \\\\ \n";
end for;
tabelle_basis *:= "\\end{tabular}
\\end{center}
\\end{table}";
text *:= tabelle_basis;

text *:= "Rememer that we have our epimorphism $\\chi : \\k^\\SB \\times \\Z^\\SC \\to H^1(X,\\SOX^*)$. We next calculate a basis of $\\ker(\\chi)$.";

text *:= "\n\nSince we know that $\\ba_1^3 = 1$, we know that $[\\bb_1^3] \\in \\ker(\\bbeta_X^{*(1)})$. Using the method of \\cref{sub:basis_kernel_simple_case}, we can calculate $c \\in C_1^1(\\SU, \\SOX^*)$, such that $[\\bb_1^3] = [\\bc]$, and $c \\in \\ker(\\beta_\\SU^{*(1)}) = C_0^1(\\SU, 1 + \\SNX)$. Since $3$ is not a big exponent, we do not use reduction to calculate this power. This keeps the representation smaller. We also do not use cover reduction in this case, since this would complicate the cover in this case. $c$ is represented by the following data:";

b := H1I`LiftedGeneratorsPicRedNotRefined[1];
//bb := ReduceH1(b, 3);
bb := b^3;
c := MakeKernelInC(bb, H1I);
text *:= LatexCChainElt(c : Caption:="$c$");

text *:= "\n\nUsing the methods of \\cref{sub:basis_kernel_simple_case}, we can calculate the coordinates of $c$ with respect to $\\SB$ to be ";

lambda,_ := Coordinates1PNX(c, H1I`CNX);
assert lambda eq H1I`KernelEpimorphismCoordinates[1];

text *:= "$("*Join([Sprint(la) : la in lambda], ", ")*") \\in \\k^\\SB.$";
text *:= "\nTherefore $\\SA := ("*Join([Sprint(-la) : la in lambda], ", ")*"), (3,0))$ is a $\\Z$-basis of $\\ker(\\chi)$."; 

lambda_gen := [Random(k) : _ in [1..#H1I`BasisKernel]];
mu_gen := [-2,3];
xa := MapToC1(H1I, lambda_gen, mu_gen);

text *:= "\nWe now choose $$\\tlambda := "*LatexNumberList(lambda_gen)*", \\tmu := "*LatexNumberList(mu_gen)*",$$ and $x := \\chi(\\tlambda,\\tmu)$. $x$ is represented by the following data:";

text *:= LatexCChainElt(xa : Caption:= "$x$", OneTable := false);
// [StandardRep(b)[1] : b in H1I`BasisKernel];

lam, muu := CoordinatesH1(H1I, xa);

text *:= "We use \\cref{algo:preimage_chi} to calculate the coordinates of $x$, and get the result $(\\lambda,\\mu) = ("*LatexNumberList(lam)*", "*LatexNumberList(muu)*")$. As expected, we have $(\\lambda,\\mu) - (\\tlambda,\\tmu) = ("*LatexNumberList([lambda_gen[i] - lam[i] : i in [1..#lam]])*", "*LatexNumberList([mu_gen[i] - muu[i] : i in [1..#muu]])*") \\in \\ker(\\chi)$. This concludes this example.";

"\n"^100;
text;

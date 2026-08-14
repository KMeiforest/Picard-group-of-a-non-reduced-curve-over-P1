/*
Tests:

clear;
"\n"^30;
pp := 17;
k := GF(pp);
SetSeed(3347); a := Random(k); b := Random(k); // Z/19 + Z

time H1I := CreateH1Isomorphism(k, k!a, k!b, 2 : late_refinement := true);
time CalculateKernelEpimorphism(~H1I);

SetSeed(12345);
lambda_gen := [Random(k) : _ in [1..#H1I`BasisKernel]];
mu_gen := [Random([-5..5]) : _ in [1..#H1I`LiftedGeneratorsPicRed]];
mu_gen;

a := MapToC1(H1I, lambda_gen, mu_gen);
bb := RandomC0Element(a`Parent);

a := a*CDerivative(bb);

time lambda, mu, e := CoordinatesH1(H1I, a);
a eq MapToC1(H1I, lambda, mu)*CDerivative(e);
// MaxDegree(e);

time DifferenceInKernelEpimorphism(H1I, lambda, mu, lambda_gen, mu_gen);


///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
Test with power 3:

clear;
"\n"^30;
pp := 17;
k := GF(pp);
a := 10; b := 0;  // G = Z/10 + Z

time H1I := CreateH1Isomorphism(k, k!a, k!b, 3 : late_refinement := true);
time CalculateKernelEpimorphism(~H1I);

lambda := H1I`KernelEpimorphismCoordinates[1];
mu := [-10, 0];
InKernelEpimorphism(H1I, lambda, mu);

SetSeed(3348);
lambda_gen := [Random(k) : _ in [1..#H1I`BasisKernel]];
mu_gen := [Random([-5..5]) : _ in [1..#H1I`LiftedGeneratorsPicRed]];
lambda_gen;
mu_gen;

a := MapToC1(H1I, lambda_gen, mu_gen);
bb := RandomC0Element(a`Parent);

a := a*CDerivative(bb);

time lambda, mu, e := CoordinatesH1(H1I, a);
a eq MapToC1(H1I, lambda, mu)*CDerivative(e);
MaxDegree(e);

time in_kernel, ee := DifferenceInKernelEpimorphism(H1I, lambda, mu, lambda_gen, mu_gen);
in_kernel;
a eq MapToC1(H1I, lambda, mu)*CDerivative(bb)*CDerivative(ee)^-1;
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
Test with 3 generators:



clear;
"\n"^30;
pp := 17;
k := GF(pp);
a := 16; b := 11; // G = Z/2 + Z/6 + Z

time H1I := CreateH1Isomorphism(k, k!a, k!b, 2 : late_refinement := true);
time CalculateKernelEpimorphism(~H1I);

SetSeed(3348);
lambda_gen := [Random(k) : _ in [1..#H1I`BasisKernel]];
mu_gen := [Random([-5..5]) : _ in [1..#H1I`LiftedGeneratorsPicRed]];
lambda_gen;
mu_gen;

a := MapToC1(H1I, lambda_gen, mu_gen);
bb := RandomC0Element(a`Parent);

a := a*CDerivative(bb);

time lambda, mu, e := CoordinatesH1(H1I, a);
a eq MapToC1(H1I, lambda, mu)*CDerivative(e);
MaxDegree(e);

time in_kernel, ee := DifferenceInKernelEpimorphism(H1I, lambda, mu, lambda_gen, mu_gen);
in_kernel;
a eq MapToC1(H1I, lambda, mu)*CDerivative(bb)*CDerivative(ee)^-1;
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
Test with Q:
like 15 minutes

clear;
"\n"^30;
pp := 17;
k := Rationals();
a := -24381675; b := -46008884250; // (Z * ) Z / 2Z

time H1I := CreateH1Isomorphism(k, k!a, k!b, 3 : late_refinement := true); // works also with 2
time CalculateKernelEpimorphism(~H1I);

SetSeed(3347);
lambda_gen := [ Random([-5..5]) / Random([-5..-1] cat [1..5]) : _ in [1..#H1I`BasisKernel]];
mu_gen := [Random([-5..5]) : _ in [1..#H1I`LiftedGeneratorsPicRed]];
lambda_gen;
mu_gen;

a := MapToC1(H1I, lambda_gen, mu_gen);
bb := RandomC0Element(a`Parent);

a := a*CDerivative(bb);

time lambda, mu, e := CoordinatesH1(H1I, a);
a eq MapToC1(H1I, lambda, mu)*CDerivative(e);
MaxDegree(e);

time in_kernel, ee := DifferenceInKernelEpimorphism(H1I, lambda, mu, lambda_gen, mu_gen);
in_kernel;
a eq MapToC1(H1I, lambda, mu)*CDerivative(bb)*CDerivative(ee)^-1;
*/


declare type H1Isomorphism;

declare attributes H1Isomorphism:
    EC,
    Power,
    Cover,
    CXi,
    BasisKernel,
    LiftedGeneratorsPicRed,
    LiftedGeneratorsPicRedNotRefined,
    RefinementMaps,
    CoordinatesRelations,
    KernelEpimorphismCoordinates,
    KernelEpimorphismModuli,
    KernelEpimorphismDifferentials,
    LateRefinement;


intrinsic CreateH1Isomorphism(k::Fld, a::FldElt, b::FldElt, Power::RngIntElt : late_refinement := true) -> H1Isomorphism
    {}
    H1I := New(H1Isomorphism);
    H1I`LateRefinement := late_refinement;

    H1I`Power := Power;
    H1I`EC := CreateECD(k, k!a, k!b);
    X := H1I`EC`X;
    GensToComplete(~H1I`EC);
    gens := H1I`EC`Generators;

    if late_refinement then
        lifted_gens := [* g`CohomElt : g in H1I`EC`GeneratorNotRefined *];
    else
        lifted_gens := [* g`CohomElt : g in H1I`EC`Generators *];
    end if;
    // i := 2;
    for i in [2..Power] do
        lifted_gens := [* LiftingCycleCC(g) : g in lifted_gens *];
    end for;

    if late_refinement then
        H1I`LiftedGeneratorsPicRedNotRefined := [* Copy(g) : g in lifted_gens *];
        Ui := [ Cover(g) : g in lifted_gens ];
        U, sig_i := CommonRefinement(lifted_gens[1]`Parent`Curve, Ui);
        H1I`RefinementMaps := sig_i;
        for i in [1..#lifted_gens] do
            lifted_gens[i] := PassingToRefinement(lifted_gens[i], U, sig_i[i]);
        end for;
    else
        U := Cover(lifted_gens[1]);
    end if;
    // for i in [1..#lifted_gens] do
    //     assert ChangePowerTo(lifted_gens[i], 1) eq H1I`EC`Generators[i]`CohomElt;
    // end for;

    H1I`LiftedGeneratorsPicRed := lifted_gens;

    H1I`BasisKernel := BasisOfKernelOXComplete(lifted_gens[1]`Parent);
    H1I`Cover := U;

    // CalculateKernelEpimorphism(~H1I);

    return H1I;
end intrinsic;

intrinsic MapToC1(H1I::H1Isomorphism, lambda::[FldElt], mu::[RngIntElt]) -> CChainElt
    {}
    a :=  OXToOXS(LinearCombinationByAddition(lambda, H1I`BasisKernel));
    a *:= LinearCombinationPowers(mu, H1I`LiftedGeneratorsPicRed);
    return a;
end intrinsic;

intrinsic CoordinatesPicRed(H1I::H1Isomorphism, a::CChainElt) -> SeqEnum[RngIntElt], CChainElt
    {}
    ared := ChangePowerTo(a, 1);
    mu, b, _ := CohomologyCoordinatesFull(ared, H1I`EC);
    return mu, b;
end intrinsic;

intrinsic CoordinatesH1(H1I::H1Isomorphism, a::CChainElt) -> SeqEnum[FldElt], SeqEnum[RngIntElt], CChainElt
    {}
    mu, bred := CoordinatesPicRed(H1I, a);
    b := ChangePowerTo(bred, H1I`Power : U := H1I`Cover);
    amu := LinearCombinationPowers(mu, H1I`LiftedGeneratorsPicRed);
    adiff := a*amu^-1*CDerivative(b^-1);
    assert3 InKernelC(adiff : red := true);
    lambda, _, cc := CoordinatesKernelComplete(adiff);
    c := OXToOXS(cc);

    e := b*c;
    assert2 a eq MapToC1(H1I, lambda, mu) * CDerivative(e);
    return lambda, mu, e;
end intrinsic;

intrinsic CoordinatesTorsionElements(H1I::H1Isomorphism, i::RngIntElt) -> SeqEnum[FldElt], RngIntElt, CChainElt
    {}
    bred, r := TorsionToC0(H1I`EC, i : late_refinement := H1I`LateRefinement);
    if r eq 0 then
        if H1I`LateRefinement then
            CC := ChangePTo(H1I`LiftedGeneratorsPicRedNotRefined[i]`Parent, 0);
        else
            CC := ChangePTo(H1I`LiftedGeneratorsPicRed[i]`Parent, 0);
        end if;
        return [ H1I`EC`k!0 : _ in [1..#H1I`BasisKernel] ], 0, UnitChain(CC);
    end if;
    b1 := ChangePowerTo(bred, H1I`Power);
    if H1I`LateRefinement then
        a := H1I`LiftedGeneratorsPicRedNotRefined[i]^r*CDerivative(b1)^-1;
    else
        a := H1I`LiftedGeneratorsPicRed[i]^r*CDerivative(b1)^-1;
    end if;
    coord, _, b2 := CoordinatesKernelComplete(a);
    b := b1*OXToOXS(b2);
    return coord, r, b;
end intrinsic;

intrinsic CalculateKernelEpimorphism(~H1I::H1Isomorphism)
    {}
    H1I`KernelEpimorphismModuli := [];
    H1I`KernelEpimorphismCoordinates := [];
    H1I`KernelEpimorphismDifferentials := [];
    for i in [1..#H1I`LiftedGeneratorsPicRed] do
        coord, r, b := CoordinatesTorsionElements(H1I, i);
        Append(~H1I`KernelEpimorphismModuli, r);
        Append(~H1I`KernelEpimorphismCoordinates, coord);
        bb := PassingToRefinement(b, H1I`Cover, H1I`RefinementMaps[i]);
        Append(~H1I`KernelEpimorphismDifferentials, bb);
    end for;
end intrinsic;

intrinsic InKernelEpimorphism(H1I::H1Isomorphism, lambda::[FldElt], mu::[RngIntElt]) -> BoolElt, CChainElt
    {}
    assert #mu eq #H1I`KernelEpimorphismModuli;
    assert #lambda eq #H1I`BasisKernel;

    accumulated_coordinates := [ H1I`EC`k!0 : _ in [1..#lambda] ];
    b := UnitChain(ChangePTo(H1I`LiftedGeneratorsPicRed[1]`Parent, 0));

    for i in [1..#mu] do
        r := H1I`KernelEpimorphismModuli[i];
        if r eq 0 then
            if not mu[i] eq 0 then
                return false;
            end if;
        else
            if not mu[i] mod r eq 0 then
                return false;
            else
                u := mu[i] div r;
                coord := H1I`KernelEpimorphismCoordinates[i];
                accumulated_coordinates := [accumulated_coordinates[j] - u*coord[j] : j in [1..#coord]];
                b *:= H1I`KernelEpimorphismDifferentials[i]^u;
            end if;
        end if;
    end for;
    if lambda eq accumulated_coordinates then
        assert2 MapToC1(H1I, lambda, mu) eq CDerivative(b);
    end if;
    return lambda eq accumulated_coordinates, b;
end intrinsic;

intrinsic DifferenceInKernelEpimorphism(H1I::H1Isomorphism, lambda1::[FldElt], mu1::[RngIntElt], lambda2::[FldElt], mu2::[RngIntElt]) -> BoolElt, CChainElt
    {}
    lambda := [lambda1[i] - lambda2[i] : i in [1..#lambda1]];
    mu := [mu1[i] - mu2[i] : i in [1..#mu1]];
    return InKernelEpimorphism(H1I, lambda, mu);
end intrinsic;
/*
Tests:
like 30 seconds

clear;
"\n"^30;
pp := 17;
k := GF(pp);
SetSeed(3347); a := Random(k); b := Random(k); // Z/19 + Z

time H1I := CreateH1Isomorphism(k, k!a, k!b, 2);
SetAssertions(1);
time CalculateKernelEpimorphism(~H1I);

SetSeed(3348);
lambda_gen := [Random(k) : _ in [1..#H1I`BasisKernel]];
mu_gen := [Random([-5..5]) : _ in [1..#H1I`LiftedGeneratorsPicRed]];
// mu_gen := [-2, 5];
lambda_gen;
mu_gen;

a := MapToC1(H1I, lambda_gen, mu_gen);
bb := RandomC0Element(a`Parent);

a := a*CDerivative(bb);
SetAssertions(1); // Otherwise, this takes ages...
time lambda, mu := CoordinatesH1(H1I, a);
mu;
time DifferenceInKernelEpimorphism(H1I, lambda, mu, lambda_gen, mu_gen);

///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
Test with power 3:

Like 20 minutes

clear;
"\n"^30;
pp := 17;
k := GF(pp);
SetSeed(3347); a := Random(k); b := Random(k); // Z/19 + Z

time H1I := CreateH1Isomorphism(k, k!a, k!b, 3);
SetAssertions(1);
time CalculateKernelEpimorphism(~H1I);

SetSeed(3348);
lambda_gen := [Random(k) : _ in [1..#H1I`BasisKernel]];
mu_gen := [Random([-5..5]) : _ in [1..#H1I`LiftedGeneratorsPicRed]];
lambda_gen;
mu_gen;

a := MapToC1(H1I, lambda_gen, mu_gen);
bb := RandomC0Element(a`Parent);

a := a*CDerivative(bb);
SetAssertions(1); // Otherwise, this takes ages...
time lambda, mu := CoordinatesH1(H1I, a);
mu;
time DifferenceInKernelEpimorphism(H1I, lambda, mu, lambda_gen, mu_gen);


///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
Test with 3 generators and power 3
Takes like 1,5 hours


clear;
"\n"^30;
pp := 17;
// pp := 3347;
k := GF(pp);
a := k!16; b := k!11; // G = Z/2 + Z/6 + Z

time H1I := CreateH1Isomorphism(k, k!a, k!b, 3);
SetAssertions(1);
time CalculateKernelEpimorphism(~H1I);

SetSeed(3348);
lambda_gen := [Random(k) : _ in [1..#H1I`BasisKernel]];
mu_gen := [Random([-5..5]) : _ in [1..#H1I`LiftedGeneratorsPicRed]];
lambda_gen;
mu_gen;

a := MapToC1(H1I, lambda_gen, mu_gen);
bb := RandomC0Element(a`Parent);

a := a*CDerivative(bb);
SetAssertions(1); // Otherwise, this takes ages...
time lambda, mu := CoordinatesH1(H1I, a);
mu;
time DifferenceInKernelEpimorphism(H1I, lambda, mu, lambda_gen, mu_gen);

///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
Test with big prime and power 3:
like an hour or so...

clear;
"\n"^30;
pp := 3347;
k := GF(pp);
SetSeed(3347); a := Random(k); b := Random(k); // Z/2 + Z/1684 + Z

time H1I := CreateH1Isomorphism(k, k!a, k!b, 3);
SetAssertions(1);
time CalculateKernelEpimorphism(~H1I);

SetSeed(123123411);
lambda_gen := [Random(k) : _ in [1..#H1I`BasisKernel]];
mu_gen := [Random([-5..5]) : _ in [1..#H1I`LiftedGeneratorsPicRed]];
lambda_gen;
mu_gen;

a := MapToC1(H1I, lambda_gen, mu_gen);
bb := RandomC0Element(a`Parent);

a := a*CDerivative(bb);
SetAssertions(1); // Otherwise, this takes ages...
time lambda, mu := CoordinatesH1(H1I, a);
mu;
time DifferenceInKernelEpimorphism(H1I, lambda, mu, lambda_gen, mu_gen);

///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////
Test with Q:

clear;
"\n"^30;
pp := 17;
k := Rationals();
a := -24381675; b := -46008884250; // (Z * ) Z / 2Z

SetAssertions(0);
time H1I := CreateH1Isomorphism(k, k!a, k!b, 2);
time CalculateKernelEpimorphism(~H1I);

SetSeed(3347);
lambda_gen := [Random(k) : _ in [1..#H1I`BasisKernel]]; // random in Q does not work...
mu_gen := [Random([-5..5]) : _ in [1..#H1I`LiftedGeneratorsPicRed]];
lambda_gen;
mu_gen;

a := MapToC1(H1I, lambda_gen, mu_gen);
bb := RandomC0Element(a`Parent);

a := a*CDerivative(bb);
SetAssertions(1); // Otherwise, this takes ages...
time lambda, mu := CoordinatesH1(H1I, a);
mu;
time DifferenceInKernelEpimorphism(H1I, lambda, mu, lambda_gen, mu_gen);
*/


/*
Test with new method...

clear;
"\n"^30;
pp := 17;
k := GF(pp);
SetSeed(3347); a := Random(k); b := Random(k); // Z/19 + Z

time H1I := CreateH1Isomorphism(k, k!a, k!b, 3 : NewMethod := true);
SetAssertions(1);

SetSeed(3348);
lambda_gen := [Random(k) : _ in [1..#H1I`BasisKernel]];
mu_gen := [Random([-5..5]) : _ in [1..#H1I`LiftedGeneratorsPicRed]];
lambda_gen;
mu_gen;

a := MapToC1(H1I, lambda_gen, mu_gen);
bb := RandomC0Element(a`Parent);

a := a*CDerivative(bb);
SetAssertions(1); // Otherwise, this takes ages...
time lambda, mu := CoordinatesH1(H1I, a);
mu;
time DifferenceInKernelEpimorphism(H1I, lambda, mu, lambda_gen, mu_gen);
*/


declare type H1Isomorphism;

declare attributes H1Isomorphism:
    EC,
    Power,
    Cover,
    CXi,
    BasisKernel,
    CNX,
    LiftedGeneratorsPicRed,
    LiftedGeneratorsPicRedNotRefined,
    RefinementMaps,
    CoordinatesRelations,
    KernelEpimorphismCoordinates,
    KernelEpimorphismModuli,
    KernelEpimorphismDifferentials,
    LateRefinement,
    NewMethod;


intrinsic CreateH1Isomorphism(k::Fld, a::FldElt, b::FldElt, Power::RngIntElt : NewMethod := false) -> H1Isomorphism
    {}
    H1I := New(H1Isomorphism);

    H1I`NewMethod := NewMethod;

    H1I`Power := Power;
    H1I`EC := CreateECD(k, k!a, k!b);
    X := H1I`EC`X;
    GensToComplete(~H1I`EC);
    // gens := H1I`EC`Generators; // This is not used again
    // These are not good generators anyway, since they are pushed in a common refinement.
    // I am not changing this to not break anything, but do not use EC`Generators
    // EC`GeneratorNotRefined should be used!
    // (I am not fixing that type, btw.)

    if NewMethod then
        lifted_gens := [* LiftingFull(g`CohomElt, Power) : g in H1I`EC`GeneratorNotRefined *];
    else
        lifted_gens := [* g`CohomElt : g in H1I`EC`GeneratorNotRefined *];
        for i in [2..Power] do
            lifted_gens := [* LiftingCycleCC(g) : g in lifted_gens *];
        end for;
    end if;

    H1I`LiftedGeneratorsPicRedNotRefined := [* Copy(g) : g in lifted_gens *];
    Ui := [ Cover(g) : g in lifted_gens ];
    U, sig_i := CommonRefinement(lifted_gens[1]`Parent`Curve, Ui);
    H1I`RefinementMaps := sig_i;
    for i in [1..#lifted_gens] do
        lifted_gens[i] := PassingToRefinement(lifted_gens[i], U, sig_i[i]);
    end for;
    // for i in [1..#lifted_gens] do
    //     assert ChangePowerTo(lifted_gens[i], 1) eq H1I`EC`Generators[i]`CohomElt;
    // end for;

    H1I`LiftedGeneratorsPicRed := lifted_gens;

    if NewMethod then
        CNX := Copy(lifted_gens[1]`Parent);
        CNX`Type := "add";
        CNX`Cover := StandardCover(CNX`Curve);
        BasisNX(~CNX);
        H1I`CNX := CNX;
        Cadd := Copy(lifted_gens[1]`Parent);
        Cadd`Type := "add";
        H1I`BasisKernel := [ MapFromStandard(Cadd)(ExpAdd(b)) : b in CNX`BasisH1NX[1] ];
    else
        H1I`BasisKernel := BasisOfKernelOXComplete(lifted_gens[1]`Parent);
    end if;
    H1I`Cover := U;

    CalculateKernelEpimorphism(~H1I);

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
    mu := CohomologyCoordinates(ared, H1I`EC);
    return mu;
end intrinsic;

intrinsic CoordinatesH1(H1I::H1Isomorphism, a::CChainElt) -> SeqEnum[FldElt], SeqEnum[RngIntElt]
    {}
    mu := CoordinatesPicRed(H1I, a);
    if IsFinite(H1I`EC`k) then
        adiff := LinearCombinationBasisRepH1( [* a *] cat H1I`LiftedGeneratorsPicRedNotRefined, [1] cat [ -muu : muu in mu] );
        adiff := MakeKernelInC(adiff, H1I);
        assert3 InKernelC(adiff : red := true);
    else
        adiff := a * (LinearCombinationPowers(mu, H1I`LiftedGeneratorsPicRed))^-1;
        adiff := MakeKernelInC(adiff, H1I);
    end if;
    if H1I`NewMethod then
        lambda, _ := Coordinates1PNX(adiff, H1I`CNX);
    else
        lambda, _, _ := CoordinatesKernelComplete(adiff);
    end if;
    return lambda, mu;
end intrinsic;

intrinsic CoordinatesTorsionElements(H1I::H1Isomorphism, i::RngIntElt) -> SeqEnum[FldElt], RngIntElt
    {}
    r := TorsionPowers(H1I`EC, i);
    if r eq 0 then
        return [ H1I`EC`k!0 : _ in [1..#H1I`BasisKernel] ], 0;
    end if;
    if IsFinite(H1I`EC`k) then
        aa := ReduceH1(H1I`LiftedGeneratorsPicRedNotRefined[i], r); // is only in the Kernel of H1, not C1
        a := MakeKernelInC(aa, H1I);
    else
        aa := H1I`LiftedGeneratorsPicRedNotRefined[i]^r;
        a := MakeKernelInC(aa, H1I);
    end if;
    if H1I`NewMethod then
        coord, _ := Coordinates1PNX(a, H1I`CNX);
    else
        coord, _, _ := CoordinatesKernelComplete(a);
    end if;
    return coord, r;
end intrinsic;

intrinsic CalculateKernelEpimorphism(~H1I::H1Isomorphism)
    {}
    H1I`KernelEpimorphismModuli := [];
    H1I`KernelEpimorphismCoordinates := [];
    for i in [1..#H1I`LiftedGeneratorsPicRedNotRefined] do
        coord, r := CoordinatesTorsionElements(H1I, i);
        Append(~H1I`KernelEpimorphismModuli, r);
        Append(~H1I`KernelEpimorphismCoordinates, coord);
    end for;
end intrinsic;

intrinsic InKernelEpimorphism(H1I::H1Isomorphism, lambda::[FldElt], mu::[RngIntElt]) -> BoolElt
    {}
    assert #mu eq #H1I`KernelEpimorphismModuli;
    assert #lambda eq #H1I`BasisKernel;

    accumulated_coordinates := [ H1I`EC`k!0 : _ in [1..#lambda] ];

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
            end if;
        end if;
    end for;
    return lambda eq accumulated_coordinates;
end intrinsic;

intrinsic DifferenceInKernelEpimorphism(H1I::H1Isomorphism, lambda1::[FldElt], mu1::[RngIntElt], lambda2::[FldElt], mu2::[RngIntElt]) -> BoolElt
    {}
    lambda := [lambda1[i] - lambda2[i] : i in [1..#lambda1]];
    mu := [mu1[i] - mu2[i] : i in [1..#mu1]];
    return InKernelEpimorphism(H1I, lambda, mu);
end intrinsic;

// Given an element in the kernel of H, make it into an element of the kernel of C
intrinsic MakeKernelInC(a::CChainElt, H1I::H1Isomorphism) -> CChainElt
    {}
    return MakeKernelInC(a, H1I`EC);
end intrinsic;

// Given an element in the kernel of H, make it into an element of the kernel of C
intrinsic MakeKernelInC(a::CChainElt, EC::EllipticCurveWithData) -> CChainElt
    {}
    ared := ChangePowerTo(a, 1);
    lambda, b, _ := CohomologyCoordinatesFull(ared, EC);
    assert2 lambda eq [0 : _ in lambda];
    // assert ared eq CDerivative(b);
    db := CDerivative(ChangePowerTo(b, a`Parent`Curve`Power : U := Cover(a)))^-1;
    aa := a*db;
    assert3 InKernelC(aa : red := true);
    return aa;
end intrinsic;

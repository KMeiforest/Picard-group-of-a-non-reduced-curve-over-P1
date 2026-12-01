// New methods, with 1 + NX \cong NX

NewTryNX := true;

/*
ExpAdd:
Given:
    - a in C^p(U,NX)
Return
    - Exp(a) - 1 in C^p(U,NX)
LogAdd:
    The inverse

Test:

X := CreateEllipticCurveOverP1(Rationals(), 1,1 : Power := 3);
A<y> := X`A0inf; kx<x> := BaseRing(A);
b1 := (1 + y/x^2 + 1/x); b2 := (1 - y/x^2 - 1/x); d1 := (1+y); d2 := (1-y); U := [* [b1,b2],[d1,d2] *];
C := New(CechChain); C`Cover := U; C`Curve := Copy(X); C`Power := 1; C`Type := "mult";
C`Localisation := false;

B := BasisOfKernelOXComplete(C);
a := B[1];
ExpAdd(a);
a eq LogAdd(ExpAdd(a));
*/
intrinsic ExpAdd(a::CChainElt : UseStandardRep := true) -> CChainElt
    {}
    assert a`Parent`Type eq "add";
    if IsUnitChain(a) then
        return a;
    end if;


    CalculatePowers(~a : UseStandardRep := UseStandardRep);
    ret := &+[ (1 / Factorial(i)) * a`Powers[i] : i in [1..#a`Powers] ];
    if a`Parent`Power eq 1 and UseStandardRep then
        StandardRep(~ret);
        assert3 CheckStandardRep(ret);
    end if;
    return ret;
end intrinsic;


intrinsic LogAdd(a::CChainElt : UseStandardRep := true) -> CChainElt
    {}
    assert a`Parent`Type eq "add";
    if IsUnitChain(a) then
        return a;
    end if;

    CalculatePowers(~a : UseStandardRep := UseStandardRep);
    ret := &+[ (-1)^(i + 1) * (1 / i) * a`Powers[i] : i in [1..#a`Powers] ];
    if a`Parent`Power eq 1 and UseStandardRep then
        StandardRep(~ret);
        assert3 CheckStandardRep(ret);
    end if;
    return ret;
end intrinsic;

intrinsic Exp(a::CChainElt : UseStandardRep := false) -> CChainElt
    {}
    return OXToOXS(ExpAdd(a : UseStandardRep := UseStandardRep));
end intrinsic;

intrinsic Log(a::CChainElt : UseStandardRep := false) -> CChainElt
    {}
    return LogAdd(OXSToOX(a) : UseStandardRep := UseStandardRep);
end intrinsic;


/*
Given:
    - a in C_1^1(U,OXr^*)
    - n in N
return:
    - b in C_1^1(U,OX^*), where NX^n = 0, such that b :-> a
pp := 17;
k := GF(pp);
SetSeed(3347); a := Random(k); b := Random(k); // Z/19 + Z
EC := CreateECD(k, k!a, k!b);
X := EC`X;
GensToComplete(~EC);
a := EC`GeneratorNotRefined[1]`CohomElt;
LiftingFull(a, 3);

//////////////////////////////////////////////////////////////////////
//////////////////////////////////////////////////////////////////////
Comparing:
time LiftingFull(a, 2);
time LiftingCycleCC(a);

time LiftingFull(a, 3);
time LiftingCycleCC(LiftingCycleCC(a));

time _ := LiftingFull(a, 4);
time _ := LiftingCycleCC(LiftingCycleCC(LiftingCycleCC(a)));

time _ := LiftingFull(a, 5);
time _ := LiftingCycleCC(LiftingCycleCC(LiftingCycleCC(LiftingCycleCC(a))));
*/
intrinsic LiftingFull(a::CChainElt, n::RngIntElt) -> CChainElt
    {}
    require IsCBoundary(a) : "da has to be 0";
    assert a`Parent`Type eq "mult";
    assert a`Parent`Curve`Power eq 1;
    ls := ChangePowerTo(a, n);
    k := CDerivative(ls);

    kOX := LogAdd(OXSToOX(k));
    ksOX := AntiderivativeCechChain(kOX);
    ks := OXToOXS(ExpAdd(ksOX : UseStandardRep := false));

    l := CombineCC(ls, Inverse(ks));
    assert2 IsCBoundary(l);
    assert2 ChangePowerTo(l,1) eq a;
    return l;
end intrinsic;


// Carefull: This is dangerous, since in general, this is not a legal element
intrinsic '*' (u::RngUPolElt, a::CChainElt) -> CChainElt
    {}
    elm := AssociativeArray();
    A := FractionBaseRing(a);
    for key in Keys(a`Element) do
        elm[key] := (A!u)*a`Element[key];
    end for;
    c := CreateCChainElt(a`Parent, elm);
    if HasAttribute(a, "StandardRep") then
        c`StandardRep := [* u*a`StandardRep[1], u*a`StandardRep[2] *];
    end if;
    return c;
end intrinsic;

intrinsic '/' (a::CChainElt, u::RngUPolElt) -> CChainElt
    {}
    A := FractionBaseRing(a);
    c := Copy(a);
    for key in Keys(c`Element) do
        is_div, div_res := IsDivisibleBy(c`Element[key]`Numerator, (A!u));
        assert3 is_div;
        c`Element[key]`Numerator := div_res;
    end for;
    if HasAttribute(a, "StandardRep") then
        c`StandardRep := [* a`StandardRep[1] / u, a`StandardRep[2] / u *];
    end if;
    return c;
end intrinsic;

/*
Calculate a k-basis of NX

Test:

"\n"^30;
clear;
pp := 17;
k := GF(pp);
SetSeed(3347); a := Random(k); b := Random(k); // Z/19 + Z
EC := CreateECD(k, k!a, k!b);
X := EC`X;
GensToComplete(~EC);
a := EC`GeneratorNotRefined[1]`CohomElt;
aa := LiftingFull(a, 3);

C := aa`Parent;
    Cadd := Copy(C);
    Cadd`Type := "add";
// C := Cadd;

B, pos, diff_L := BasisNX(Cadd);
*/

// Careful: NOT deterministic..
// I dont understand why...
intrinsic BasisNX(~C::CechChain)
    {}
    if NewTryNX then
        CalculateBasisNX(~C`Curve`H);
        Basis := C`Curve`H`BNX_H1;
        BasisC := SwitchFamilyFromStandardH1(C, Basis);
        C`BasisH1NX := [* BasisC *]; // backwards compatibility...
    else
        CalculateBasisNX(~C`Curve`H); // test...
        assert C`Type eq "add";
        if HasAttribute(C, "BasisH1NX") then
            return;
        end if;
        X := C`Curve;
        r := GeneratorOfIdeal(X);

        BOX := BasisH1OX(C);
        NX_gen := [ r * b : b in BOX]; // This is a generating system of NX
        // Careful: r*b is quite dangerous, since in general, this does not produce
        // legal elements. It is ok here, since BOX comes from an element
        // over the standard cover...
        M_list := [];
        diff_list := [];
        for b in NX_gen do
            coord, diff_elt := CoordinateMapH1(b);
            Append(~M_list, coord);
            Append(~diff_list, diff_elt);
        end for;
        M := Matrix(M_list);
        // M := Matrix([ CoordinateMapH1(b) : b in NX_gen ]);
        // This is slow, should be faster
        // I think I should only work with the standard rep...
        E, P := EchelonForm(M);
        FM := FamilyMultiplication(NX_gen,Transpose(P));
        FM2 := FamilyMultiplication(BOX, Transpose(E)); // here are problems with the ds
        // diff_list := [* d : d in diff_list *];
        diff_FM := FamilyMultiplicationNoList(diff_list, Transpose(P));
        assert3 &and [ FM[i] eq FM2[i] + CDerivative(diff_FM[i]) : i in [1..#FM] ];
        pos := Minimum([ i : i in [1..#FM] | E[i,i] ne 1 ]);
        BNX := [ FM[i] : i in [1..#FM] | i ne pos];
        assert3 &and [InNX(b) : b in BNX ];
        C`BasisH1NX := [* BNX, pos, diff_FM *];
    end if;
end intrinsic;

intrinsic BasisNX(C::CechChain) -> .
    {}
    BasisNX(~C);
    return Explode(C`BasisH1NX);
end intrinsic;

intrinsic RandomNX0Element(C::CechChain) -> CChainElt
    {}
    a := RandomC0Element(C);
    r := GeneratorOfIdeal(C`Curve);
    rinf := r / BaseRing(Parent(r)).1^4;
    A := FractionBaseRing(a);
    for key in Keys(a`Element) do
        if key[1] lt 0 then
            a`Element[key]`Numerator *:= A!rinf;
        else
            a`Element[key]`Numerator *:= A!r;
        end if;
    end for;
    return Copy(a : check_numerators := true);
end intrinsic;

/*
Calculates the coordinates in NX

Test:
B, pos, diff_L as in test for BasisNX

SetSeed(123123);
lambda_gen := [Random(k) : _ in [1..#B]];
a := seq_to_elt(B, lambda_gen);
a +:= CDerivative(RandomNX0Element(a`Parent));
InNX(a);
_ := Copy(a : check_numerators := true);

lambda, ta := CoordinatesNX(a);
lambda eq lambda_gen;
*/
intrinsic CoordinatesNX(a::CChainElt) -> SeqEnum[FldElt], CChainElt
    {}
    if NewTryNX then
        lambda, tta := CoordinateMapH1NX(a);
        BNX := a`Parent`BasisH1NX[1];
    else
        assert2 a`Parent`Type eq "add";
        BNX, pos, diff_L := BasisNX(a`Parent);
        assert2 InNX(a);
        lambda_H1, ta := CoordinateMapH1(a);
        // a eq seq_to_elt(BOX, lambda_H1) + CDerivative(ta);
        // a eq seq_to_elt(FM2, lambda_H1) + CDerivative(ta);
        lambda := [ lambda_H1[i] : i in [1..#lambda_H1] | i ne pos ];
        diff_LL := [diff_L[i] : i in [1..#diff_L] | i ne pos];
        tta := ta - seq_to_elt(diff_LL, lambda);
    //	FullPrint(a);
    //	FullPrint(seq_to_elt(BNX, lambda) + CDerivative(tta));
    //	FullPrint(CDerivative(tta));
    end if;
    assert2 InNX(tta);
    assert2 a eq seq_to_elt(BNX, lambda) + CDerivative(tta);
    return lambda, tta;
end intrinsic;


// C should already have done the basis calculation for NX...
// This is messy. It would be better to do the calculations on the H-level...
// Dont have time for that right now...
/*
Test:
pp := 17;
k := GF(pp);
SetSeed(3347); a := Random(k); b := Random(k); // Z/19 + Z
EC := CreateECD(k, k!a, k!b);
X := EC`X;

X := ChangePowerTo(X, 3);
C := New(CechChain); C`Cover := StandardCover(X); C`Curve := Copy(X); C`Power := 1; C`Type := "add"; C`Localisation := false;
BasisNX(~C);

GensToComplete(~EC);
a := EC`GeneratorNotRefined[1]`CohomElt;
aa := LiftingFull(a, 3);
CC := aa`Parent;
CC`Type := "add";
BCC := [MapFromStandard(CC)(b) : b in C`BasisH1NX[1]];

SetSeed(123123);
lambda_gen := [Random(k) : _ in [1..#BCC]];
a := seq_to_elt(BCC, lambda_gen);
a +:= CDerivative(RandomNX0Element(a`Parent));
InNX(a);
_ := Copy(a : check_numerators := true);

lambda, ta := CoordinatesNXGivenBasis(a, C);
lambda eq lambda_gen;


*/
intrinsic CoordinatesNXGivenBasis(a::CChainElt, C::CechChain) -> SeqEnum[FldElt], CChainElt
    {}
    assert2 a`Parent`Type eq "add";
    aStandard, ta1 := Explode(StandardRep(a));
    aStandard`Parent := C;
    lambda, ta2 := CoordinatesNX(aStandard);
    C0 := Copy(a`Parent);
    C0`Power := 0;
    ta := -ta1 + MapFromStandard(C0)(ta2);
    // assert3 a eq seq_to_elt([MapFromStandard(a`Parent)(b) : b in C`BasisH1NX[1]], lambda) + CDerivative(ta);
    return lambda, ta;
end intrinsic;


/*
Calculates the coordinates for elements in C_1^1(1 + NX)

Test:
B, pos, diff_L as in test for BasisNX
SetSeed(123123123);
lambda_gen := [Random(k) : _ in [1..#B]];

Bexp := [ExpAdd(b) : b in B];

aa := LinearCombinationByAddition(lambda_gen, Bexp);
a := OXToOXS(aa);
a eq Exp(seq_to_elt(B, lambda_gen));

lambda, ta := Coordinates1PNX(a, [*B, pos, diff_L*]);
lambda eq lambda_gen;
*/
intrinsic Coordinates1PNX(a::CChainElt, Basis::List) -> SeqEnum[FldElt], CChainElt
    {}
    assert2 a`Parent`Type eq "mult";
    aNX := Log(a);
    aNX`Parent`BasisH1NX := Basis;
    lambda, ta := CoordinatesNX(aNX);
    tta := Exp(ta);
    // assert3 a eq OXToOXS(LinearCombinationByAddition(lambda, [ExpAdd(b) : b in Basis[1]]))*CDerivative(tta);
    return lambda, tta;
end intrinsic;

intrinsic Coordinates1PNX(a::CChainElt, C::CechChain) -> SeqEnum[FldElt], CChainElt
    {}
    assert2 a`Parent`Type eq "mult";
    assert3 IsCBoundary(a);
    aNX := Log(a);
    lambda, ta := CoordinatesNXGivenBasis(aNX, C);
    tta := Exp(ta);
    // assert3 a eq OXToOXS(LinearCombinationByAddition(lambda, [ExpAdd(b) : b in Basis[1]]))*CDerivative(tta);
    return lambda, tta;
end intrinsic;


/////////////////////////////////////////////////////////////////////////
/////////////////////////////////////////////////////////////////////////
/////////////////////////////////////////////////////////////////////////
/////////////////////////////////////////////////////////////////////////
/////////////////////////////////////////////////////////////////////////
// For the demonstation:
intrinsic ShiftIntoCommonRefinement(L::List) -> List
    {}
    LL := [* Copy(g) : g in L *];
    Ui := [ Cover(g) : g in LL ];
    U, sig_i := CommonRefinement(L[1]`Parent`Curve, Ui);
    for i in [1..#L] do
        LL[i] := PassingToRefinement(L[i], U, sig_i[i]);
    end for;
    return LL;
end intrinsic;

intrinsic CalculateBasisOfNX(lifted_gens::List) -> CechChain, SeqEnum
    {}
    lifted_gens_common_refinement := ShiftIntoCommonRefinement(lifted_gens);
    C := lifted_gens_common_refinement[1]`Parent;
    CNX := Copy(C);
    CNX`Type := "add";
    CNX`Cover := StandardCover(CNX`Curve);
    BasisNX(~CNX);
    Cadd := Copy(C);
    Cadd`Type := "add";
    BasisOfNX := [ MapFromStandard(Cadd)(ExpAdd(b)) : b in CNX`BasisH1NX[1] ];
    return CNX, BasisOfNX;
end intrinsic;

intrinsic RaiseToPower(u::CChainElt, r::RngIntElt, EC::EllipticCurveWithData) -> CChainElt
    {}
    aa := ReduceH1(u, r);
    return MakeKernelInC(aa, EC);
    // // aaa := MakeKernelInC(aa, H1I);
    // ared := ChangePowerTo(aa, 1);
    // _, b, _ := CohomologyCoordinatesFull(ared, EC);
    // db := CDerivative(ChangePowerTo(b, aa`Parent`Curve`Power : U := Cover(aa)))^-1;
    // a := aa*db;
    // return a;
end intrinsic;

intrinsic LinearCombination(u::SeqEnum, v::SeqEnum) -> CChainElt
    {}
    return OXToOXS(LinearCombinationByAddition(u, v));
end intrinsic;

intrinsic SubtractLinearCombination(a::CChainElt, mu::SeqEnum, gens::List, EC::EllipticCurveWithData) -> CChainElt
    {}
    adiff := LinearCombinationBasisRepH1( [* a *] cat gens, [1] cat [ -muu : muu in mu] );
    adiff := MakeKernelInC(adiff, EC);
    return adiff;
end intrinsic;

intrinsic CombinationPowers(mu::SeqEnum, lifted_gens::List) -> CChainElt
    {}
    lifted_gens_common_refinement := ShiftIntoCommonRefinement(lifted_gens);
    return LinearCombinationPowers(mu, lifted_gens_common_refinement);
end intrinsic;

intrinsic MapToH1(lambda_gen::., mu_gen::., BasisOfNX::., lifted_gens::.) -> .
	{}
	b := LinearCombination(lambda_gen, BasisOfNX);
	b *:= CombinationPowers(mu_gen, lifted_gens);
	return b;
end intrinsic;


intrinsic CalculateCoordinatesH1(b::., lifted_gens::., EC::., C::.) -> .
	{}
	bred := ChangePowerTo(b, 1);
	mu := CohomologyCoordinates(bred, EC);

	bdiff := SubtractLinearCombination(b, mu, lifted_gens, EC);
	time lambda := Coordinates1PNX(bdiff, C);
	return lambda, mu;
end intrinsic;

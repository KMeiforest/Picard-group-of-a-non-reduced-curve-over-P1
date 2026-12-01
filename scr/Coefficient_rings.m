/*
I want to collect functions / intrinsics here to work with the coefficient rings (of elliptic curves)
*/

////////////////////////////////////////////////////////////////////
//                                                                //
//                        Helper Functions for elliptic curves    //
//                                                                //
////////////////////////////////////////////////////////////////////

/*
Given a polynomial p in A0, check if it is in A0
*/
intrinsic PolyInA0(p::RngUPolResElt, X::CurveOverP1) -> BoolElt
    {}
    return IntMaximum( [ Degree(Denominator(c)) : c in Coefficients(p) ] ) eq 0;
end intrinsic;

intrinsic PolyInAinf(p::RngUPolResElt, X::CurveOverP1) -> BoolElt
    {}
    return PolyInA0(X`A0inf!SwitchInEC(X`P0inf!p), X);
end intrinsic;

intrinsic PolyInAi(p::RngUPolResElt, X::CurveOverP1, i::RngIntElt) -> BoolElt
    {}
    if i eq 1 then
        return PolyInAinf(p, X);
    else
        return PolyInA0(p, X);
    end if;
end intrinsic;

/*
given
    - a fraction a in Frac(k(x)[y] / I0inf)
return
    - this as a fraction over k[y,x] / I0
TODO:
    - Make this work for the inverse...
        . Do I actually need this?
Notes:
    - remember that P0 = k[y,x] (y is in the front!)
Test:
k := Rationals();

X := CreateEllipticCurveOverP1(k,1,1);
A0inf<y> := X`A0inf;
kx<x> := BaseRing(P0inf);
a := FractionSetDenum(RingOfFractionsSetDenom(A0inf),x^2 + y/x - 1/x^3, [2*y+x,y/x-y^2/x^3+x], [2,3]);
ShiftFractionIntoA0(a, X`P0inf, X`P0, X`A0);
*/
intrinsic ShiftFractionIntoA0(a::FractionElt, P0inf::RngUPol, P0::RngMPol, A0::RngMPolRes) -> FractionElt
    {}
    num, nnum := PolynomialOverLaurentIntoFraction(P0inf!a`Numerator);
    num := P0!num;
    denum := [];
    ndenum := [];
    pow := a`Powers;   
    for i in [1..#a`Denominators] do
        denumi, ndenum[i] := PolynomialOverLaurentIntoFraction(P0inf!a`Denominators[i]);
        denum[i] := P0!denumi;
    end for;
    ndenum_tot := seq_to_elt(ndenum, a`Powers);
    if ndenum_tot ge nnum then
        num := num * P0.2^(ndenum_tot - nnum);
    else
        pos := Position(denum, P0.2);
        if pos ne 0 then
            pow[pos] := pow[pos] + nnum - ndenum_tot;
        else
            Append(~denum, P0.2);
            Append(~pow, nnum - ndenum_tot);
        end if;
    end if;
    // shifting into A0:
    A0num := A0!num;
    A0denum := [A0!d : d in denum];
    b := FractionSetDenum(RingOfFractionsSetDenom(A0), A0num, A0denum, pow);
    if InverseStored(a) then
        ainv := MultInverseWithoutInverse(a); // I use this, because it does not test
        binv := ShiftFractionIntoA0(ainv, P0inf, P0, A0);
        if binv`Denominators ne b`Denominators then
            if #b`Denominators gt #binv`Denominators then
                binv`Denominators := b`Denominators;
                Append(~binv`Powers, 0);
            else
                b`Denominators := binv`Denominators;
                Append(~b`Powers, 0);
            end if;
        end if;
        b`InvNumerator := binv`Numerator;
        b`InvPowers := binv`Powers;
    end if;
    return b;
end intrinsic;

intrinsic ShiftFractionIntoA0(a::FractionElt, X::CurveOverP1) -> FractionElt
    {}
    // return ShiftFractionIntoA0(a, X`P0inf, X`P0, X`A0);
    aa := ShiftFractionIntoA0(a, X`P0inf, X`P0, X`A0);
    if InverseStored(aa) then
        assert3 TestInverse(aa);
    end if;
    return aa;
end intrinsic;

/*
Given f(y,x) in k[y,x], return g in k[y/x^2,1/x] and n in N such that x^-n*f = g for n minimal
yy := y/x^2, xx := 1/x

Do I even need this??

Adapted from ChatGPT (but that there was mostly wrong....)
*/
/*
intrinsic SwitchPolynomialA0infEC(f::RngUPolRes)
    P<y,x> := Parent(f);
    k := BaseRing(P);

    mons := Monomials(f);
    coeffs := [MonomialCoefficient(f, m) : m in mons];
    exponents := [ Exponents(m) : m in mons ]; // each is [ey, ex]

    n := Maximum([2*e[1]+e[2] : e in exponents]);

    PL<yy,xx> := PolynomialRing(k,2);
    g := PL!0;
    for i in [1..#mons] do
        g +:= coeffs[i] * yy^exponents[i][1] * xx^(n - 2*exponents[i][1] - exponents[i][2]);
    end for;
    return g, n;
end intrinsic;
*/

/*
given
    - p in k(x)[y]
calculate
    - y -> y*x^2
    - x -> x^-1
    - return p with these subsitutions
*/
/*
Test:
k := Rationals();
kx<x> := RationalFunctionField(k);
kyx<y> := PolynomialRing(kx);
p := y^2*x - 1/x^3 + y/x;
switch_in_ec_0_to_inf(p);
switch_in_ec_0_to_inf(switch_in_ec_0_to_inf(p)) eq p;
*/
intrinsic SwitchInEC(p::RngUPolElt) -> RngUPolElt
    {}
    if p eq 0 then
        return 0;
    end if;
    // y -> y*x^2
    p1 := seq_to_elt( Coefficients(p), [ (Parent(p).1*BaseRing(Parent(p)).1^2)^i : i in [0..Degree(p)]] );
    // x -> x^-1;
    p2 := InvertPolynomialOverLaurent(p1);
    return p2;
end intrinsic;

// SwitchInEC for a sequence
intrinsic SwitchInECSeq(seq::SeqEnum) -> SeqEnum
    {}
    return [ SwitchInEC(s) : s in seq ];
end intrinsic;

intrinsic SwitchInECFraction(a::FractionElt, P0inf::RngUPol, A0inf::RngUPolRes) -> FractionElt
    {}
    b := Copy(a : check_inverse := false);
    b`Numerator := A0inf!SwitchInEC(P0inf!a`Numerator);
    b`Denominators := [ A0inf!SwitchInEC(P0inf!d) : d in a`Denominators];
    if InverseStored(b) then
        b`InvNumerator := A0inf!SwitchInEC(P0inf!a`InvNumerator);
        // assert3 TestInverse(b);
        // The inverse is "wrong", because the "wrong" ideal is factored out.
        // But this does not matter...
    end if;
    return b;    
end intrinsic;

/*
Does the same thing as ShiftFractionIntoA0, but for Ainf...
*/
intrinsic ShiftFractionIntoAinf(a::FractionElt, P0inf::RngUPol, A0inf::RngUPolRes, Pinf::RngMPol, Ainf::RngMPolRes) -> FractionElt
    {}
    return ShiftFractionIntoA0(SwitchInECFraction(a, P0inf, A0inf), P0inf, Pinf, Ainf);
end intrinsic;

intrinsic ShiftFractionIntoAinf(a::FractionElt, X::CurveOverP1) -> FractionElt
    {}
    // return ShiftFractionIntoAinf(a, X`P0inf, X`A0inf, X`Pinf, X`Ainf);
    aa := ShiftFractionIntoAinf(a, X`P0inf, X`A0inf, X`Pinf, X`Ainf);
    if InverseStored(aa) then
        assert3 TestInverse(aa);
    end if;
    return aa;
end intrinsic;

intrinsic ShiftFractionIntoAi(a::FractionElt, X::CurveOverP1, i::RngIntElt) -> FractionElt
    {}
    if i eq 1 then
        return ShiftFractionIntoAinf(a, X);
    elif i eq 2 then
        return ShiftFractionIntoA0(a, X);
    else
        error "i has to be 1 or 2";
    end if;
end intrinsic;

/*
given
    - a in k[y,x] (NOT a quotient!)
return
    - the element in k(x)[y]
*/
/*
Test:
P0<y0,x0> := PolynomialRing(Rationals(),2);
p := y0^2*x0 + x0^3- y0 + 1;
kx<x> := RationalFunctionField(Rationals());
P0inf<y> := PolynomialRing(kx);
ShiftPolyFromP0(p, P0inf);
*/
intrinsic ShiftPolyFromP0(p::RngMPolElt, P0inf::RngUPol) -> RngUPolElt
    {}
    kx := BaseRing(P0inf); // k(x)
    coeffs := Coefficients(p,1); // note: they are in k[y,x], therefore I cannot directly use 'kx!coeffs'...
    kx_coeffs := [ seq_to_elt( [ BaseRing(kx)!c : c in Coefficients(coeff,2) ], [kx.1^i : i in [0..Degree(coeff,2)]] ) : coeff in coeffs ];
    return P0inf!seq_to_elt( [ c : c in kx_coeffs ], [P0inf.1^i : i in [0..Degree(p,1)] ] );
end intrinsic;

intrinsic ShiftPolyFromP0Seq(seq::SeqEnum, P0inf::RngUPol) -> SeqEnum
    {}
    return [ ShiftPolyFromP0(s, P0inf) : s in seq ];
end intrinsic;

intrinsic ShiftPolyFromA0(p::RngMPolResElt, X::CurveOverP1) -> RngUPolResElt
    {}
    return X`A0inf!(ShiftPolyFromP0(X`P0!p, X`P0inf));
end intrinsic;

intrinsic ShiftPolyFromA0(seq::[RngMPolResElt], X::CurveOverP1) -> SeqEnum[RngMPolResElt]
    {}
    return [ShiftPolyFromA0(p, X) : p in seq];
end intrinsic;

intrinsic ShiftPolyFromAinf(p::RngMPolResElt, X::CurveOverP1) -> RngUPolResElt
    {}
    return X`A0inf!(ShiftPolyFromPinf(X`Pinf!p, X`P0inf));
end intrinsic;

intrinsic ShiftPolyFromAinf(seq::[RngMPolResElt], X::CurveOverP1) -> SeqEnum[RngMPolResElt]
    {}
    return [ShiftPolyFromAinf(p, X) : p in seq];
end intrinsic;


intrinsic ShiftPolyIntoA0(p::RngUPolResElt, X::CurveOverP1) -> RngMPolResElt, RngIntElt
    {}
    pp, n := PolynomialOverLaurentIntoFraction(X`P0inf!p : kyx := X`P0);
    return X`A0!pp, n;
end intrinsic; 

intrinsic ShiftPolyIntoAinf(p::RngUPolResElt, X::CurveOverP1) -> RngMPolResElt, RngIntElt
    {}
    pp, n := PolynomialOverLaurentIntoFraction(SwitchInEC(X`P0inf!p) : kyx := X`Pinf);
    return X`Ainf!pp, n;
end intrinsic;

intrinsic ShiftPolyIntoAinf(seq::[RngUPolResElt], X::CurveOverP1) -> SeqEnum[RngMPolResElt], RngIntElt
    {}
    ret := [];
    nn := [];
    for p in seq do
        r, n := ShiftPolyIntoAinf(p, X);
        Append(~ret, r);
        Append(~nn, n);
    end for;
    n := Maximum(nn);
    ret := [ ret[i]*X`Ainf.2^(n-nn[i]) : i in [1..#nn] ];

    return ret, n;
end intrinsic;


/*
given
    - a fraction over A0
return
    - that fraction over A0inf
test:
X := CreateEllipticCurveOverP1(Rationals(),1,1);
A0<y0,x0> := X`A0;
a := FractionSetDenum(A0, y0 + x0^2 - x0 + x0*y0, [y0+1,y0-1], [2,1]);
ShiftFractionFromA0(a, X`P0, X`A0inf, X`P0inf);
b := FractionSetDenum(A0, y0, [x0], [3]);
ShiftFractionFromA0(b, X`P0, X`A0inf, X`P0inf);
*/
intrinsic ShiftFractionFromA0(a::FractionElt, P0::RngMPol, A0inf::RngUPolRes, P0inf::RngUPol) -> FractionElt
    {}
    num := ShiftPolyFromP0(P0!a`Numerator, P0inf);
    denums := ShiftPolyFromP0Seq( [ P0!d : d in a`Denominators], P0inf );
    pow := a`Powers;
    // cleaning up...
    pos := Position(denums,BaseRing(P0inf).1);
    if pos ne 0 then
        num := num / BaseRing(P0inf).1^pow[pos];
        denums := RemoveEntry(denums, pos);
        pow := RemoveEntry(pow, pos);
    end if;
    ret := FractionSetDenum(A0inf, A0inf!num, [A0inf!d : d in denums], pow);
    if not InverseStored(a) then
        return ret;
    end if;

    invnum := ShiftPolyFromP0(P0!a`InvNumerator, P0inf);
    invpow := a`InvPowers;
    // cleaning up...
    if pos ne 0 then
        invnum := invnum / BaseRing(P0inf).1^pow[pos];
        pow := RemoveEntry(pow, pos);
    end if;
    ret := FractionSetDenum(A0inf, A0inf!num, [A0inf!d : d in denums], pow, A0inf!invnum, invpow);
    return ret;
end intrinsic;

intrinsic ShiftFractionFromA0(a::FractionElt, X::CurveOverP1) -> FractionElt
    {}
    return ShiftFractionFromA0(a, X`P0, X`A0inf, X`P0inf);
end intrinsic;


// Same thing as above, but from Pinf instead of P0
/*
test:
Pinf<yinf,xinf> := PolynomialRing(Rationals(),2);
p := yinf^2*xinf + xinf^3- yinf + 1;
kx<x> := RationalFunctionField(Rationals());
P0inf<y> := PolynomialRing(kx);
ShiftPolyFromPinf(p, P0inf);
*/
intrinsic ShiftPolyFromPinf(p::RngMPolElt, P0inf::RngUPol) -> RngUPolElt
    {}
    return SwitchInEC( ShiftPolyFromP0(p, P0inf) );
end intrinsic;

intrinsic ShiftPolyFromPinfSeq(seq::SeqEnum, P0inf::RngUPol) -> SeqEnum
    {}
    return [ ShiftPolyFromPinf(s, P0inf) : s in seq ];
end intrinsic;

intrinsic ShiftFractionFromAinf(a::FractionElt, Pinf::RngMPol, A0inf::RngUPolRes, P0inf::RngUPol) -> FractionElt
    {}
    num := ShiftPolyFromPinf(Pinf!a`Numerator, P0inf);
    denums := ShiftPolyFromPinfSeq( [ Pinf!d : d in a`Denominators], P0inf );
    pow := a`Powers;
    // cleaning up...
    pos := Position(denums,1 / BaseRing(P0inf).1);
    if pos ne 0 then
        num := num * BaseRing(P0inf).1^pow[pos];
        denums := RemoveEntry(denums, pos);
        pow := RemoveEntry(pow, pos);
    end if;
    ret := FractionSetDenum(A0inf, A0inf!num, [A0inf!d : d in denums], pow);
    if not InverseStored(a) then
        return ret;
    end if;

    invnum := ShiftPolyFromPinf(Pinf!a`InvNumerator, P0inf);
    invpow := a`InvPowers;
    // cleaning up...
    if pos ne 0 then
        invnum := invnum / BaseRing(P0inf).1^pow[pos];
        pow := RemoveEntry(pow, pos);
    end if;
    ret := FractionSetDenum(A0inf, A0inf!num, [A0inf!d : d in denums], pow, A0inf!invnum, invpow);
    return ret;
end intrinsic;

intrinsic ShiftFractionFromAinf(a::FractionElt, X::CurveOverP1) -> FractionElt
    {}
    return ShiftFractionFromAinf(a, X`Pinf, X`A0inf, X`P0inf);
end intrinsic;

intrinsic ShiftFractionFromAi(a::FractionElt, X::CurveOverP1, i::RngIntElt) -> FractionElt
    {}
    if i eq 1 then
        return ShiftFractionFromAinf(a, X);
    elif i eq 2 then
        return ShiftFractionFromA0(a, X);
    else
        error "i has to be 1 or 2";
    end if;
end intrinsic;


/*
given
    - a cover U, given over k(x)
    - A0 etc. as usual
return
    - the cover, shifted into A0
*/
/*
test:
X := CreateEllipticCurveOverP1(Rationals(),1,1);
A<y> := X`A0inf; kx<x> := BaseRing(A);
c1 := y + 1; c2 := y - 1;
d1 := x*c1; d2 := x*c2; d3 := x + 1;
W := [* [x, A!1, x^2], [c1*d1,c1*d2,c1*d3,c2*d1,c2*d2,c2*d3] *];
P0inf := X`P0inf; A0 := X`A0; P0 := X`P0;
ShiftCoverIntoA0(W, A0, P0, P0inf);
*/
intrinsic ShiftCoverIntoA0(U::List, A0::RngMPolRes, P0::RngMPol, P0inf::RngUPol : checks := true) -> List
    {}
    // U1 := [];
    // needed_multiplication := [];
    // for u in U[1] do
    //   if IsDivisibleBy(P0!PolynomialOverLaurentIntoFraction(P0inf!u), P0.2) then
    //        Append(~U1, A0!P0!PolynomialOverLaurentIntoFraction(P0inf!u));
    //        Append(~needed_multiplication, false);
    //    else
    //        Append(~U1, A0.2*A0!P0!PolynomialOverLaurentIntoFraction(P0inf!u));
    //        Append(~needed_multiplication, true);
    //    end if;
    //end for;
    // U1 := [ A0.2*A0!P0!PolynomialOverLaurentIntoFraction(P0inf!u)  : u in U[1] ];
    U1 := [ A0!P0!PolynomialOverLaurentIntoFraction(P0inf!u)  : u in U[1] ];
    // The x = A0.2 is because we intersect a subset of Uinf with U0, and therefore are a subset of U0inf = D_U0(x)
    U2 := [ A0!P0!PolynomialOverLaurentIntoFraction(P0inf!u) : u in U[2] ];
    // test:
    if checks then
        for u in U[2] do
            _, n := PolynomialOverLaurentIntoFraction(P0inf!u);
            require n eq 0 : "Your cover is not given over Ainf / A0";
        end for;
    end if;
    return [* U1, U2 *];
end intrinsic;

intrinsic ShiftCoverIntoA0(U::List, X::CurveOverP1 : checks := true) -> List
    {}
    return ShiftCoverIntoA0(U, X`A0, X`P0, X`P0inf : checks := checks);
end intrinsic;

/*
does the same thing as ShiftCoverIntoA0, but into Ainf

*/
intrinsic ShiftCoverIntoAinf(U::List, Ainf::RngMPolRes, Pinf::RngMPol, P0inf::RngUPol, A0inf::RngUPolRes : checks := true) -> List
    {}
    // Uswitch := [* SwitchInECSeq(U[2]), SwitchInECSeq(U[1]) *]; // note that we also switch 1 and 2
    Uswitch := [* [ A0inf!SwitchInEC(P0inf!u) : u in U[2]], [ A0inf!SwitchInEC(P0inf!u) : u in U[1]] *];
    ret := ShiftCoverIntoA0(Uswitch, Ainf, Pinf, P0inf : checks := checks);
    return [* ret[2], ret[1] *]; // here we switch 1 and 2 back...
end intrinsic;

intrinsic ShiftCoverIntoAinf(U::List, X::CurveOverP1 : checks := true) -> List
    {}
    return ShiftCoverIntoAinf(U, X`Ainf, X`Pinf, X`P0inf, X`A0inf);
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                        Curve over P1                           //
//                                                                //
////////////////////////////////////////////////////////////////////


declare type CurveOverP1;

declare attributes CurveOverP1:
    BaseField,
    a, b, // The parameters defining the elliptic curve (if nessesary)
    r,
    P0,
    I0,
    A0, // = P0 / I0 = OX(U0)
    B0, // a k[x]-basis of A0
    Pinf,
    Iinf,
    Ainf, // same as with 0
    Binf, // same as with 0
    P0inf,
    I0inf,
    A0inf, // used to save elements of the Cech-Cohomology for easier calculations..........
    // M,  // Transformation Matrix, "B0 = Binf * M" (note that B0, Binf are given over different coordinate rings...)
        // Over what is this matrix given???
    H,
    Power,
    OtherPowers; // A list of versions of X with other powers, needed for the rings..

declare type CollectionOfCurves;;
declare attributes CollectionOfCurves: Collection, CollectionProjections;

/*
Create the elliptic Curve, given by y^2 = x^3 + a*x + b
TODO: Check if this is really an elliptic curve!
*/
intrinsic CreateEllipticCurveOverP1(k::Fld, a::RngElt, b::RngElt : Power := 1) -> CurveOverP1
    {}
    X := New(CurveOverP1);
    X`BaseField := k;
    X`a := a;
    X`b := b;

    P0<y0,x0> := PolynomialRing(k,2, "lex");
    X`P0 := P0;
    r0 := (y0^2 - x0^3 - a*x0 - b*1)^Power;
    I0 := ideal< P0 | r0 >;
    X`I0 := I0;
    X`A0 := quo< P0 | I0 >;
    Pinf<yinf,xinf> := PolynomialRing(k,2, "lex"); // yy = y / x^2, xx = x^-1
    X`Pinf := Pinf;
    rinf := (yinf^2 - xinf - a*xinf^3 - b*xinf^4)^Power; // (y/x^2)^2 = (x^3 + a*x + b)/x^4 = 1/x + a*1/x^3 + b*1/x^4
    Iinf := ideal< Pinf | rinf >;
    X`Iinf := Iinf;
    X`Ainf := quo< Pinf | Iinf >; 

    kx<x> := RationalFunctionField(k);
    P0inf<y> := PolynomialRing(kx);
    X`P0inf := P0inf;
    r0inf := (y^2 - x^3 - a*x - b)^Power;
    I0inf := ideal< P0inf | r0inf >;
    X`I0inf := I0inf;
    A0inf<y> := quo< P0inf | I0inf >;
    X`A0inf := A0inf;

    X`H := New(H1OverP1);
    X`H`kx := kx;
    PP<yy> := PolynomialRing(kx,1); // The function in H1OverP1 need RngMPol, not RngUPol...
    rr := (yy^2 - x^3 - a*x - b)^Power;

    // X`r := (yy^2 - x^3 - a*x - b);

    AA := quo< PP | rr >;

    X`H`A := AA;
    X`H`P := PP;
    X`H`r_gen := (yy^2 - x^3 - a*x - b);
    X`H`B0 := [ AA!yy^i : i in [0..2*Power - 1] ];
    X`H`Binf := [ AA!(yy/x^2)^i : i in [0..2*Power - 1] ];

    X`B0 := [ X`A0!y0^i : i in [0..2*Power - 1] ];
    X`Binf := [ X`Ainf!yinf^i : i in [0..2*Power - 1] ];

    X`Power := Power;

    Col := New(CollectionOfCurves);

    Col`Collection := AssociativeArray();
    Col`CollectionProjections := AssociativeArray();

    X`OtherPowers := Col;
    Col`Collection[Power] := X;

    return X;
end intrinsic;

// function read_powers(L)
//     return [ L[i]`Power : i in [1..#L] ];
// end function;

// Changes the power by n, but keeps the polynomial rings the same, important for Coersion
// A lot of overlap, combine??
intrinsic ChangePower(X::CurveOverP1, n::RngIntElt) -> CurveOverP1
    {}
    Power := X`Power + n;
    // pos := Position(read_powers(X`OtherPowers), Power);


    if not Power in Keys(X`OtherPowers`Collection) then
        require Power ge 1 : "The power has to be at least 1";

        XX := New(CurveOverP1);
        XX`BaseField := X`BaseField;
        a := X`a; b := X`b;
        XX`a := a;
        XX`b := b;
        XX`Power := Power;

        XX`P0 := X`P0;
        r0 := (XX`P0.1^2 - XX`P0.2^3 - a*XX`P0.2 - b*1)^Power;
        XX`I0 := ideal< XX`P0 | r0 >;;
        XX`A0:= quo< XX`P0 | XX`I0 >;

        XX`Pinf := X`Pinf;
        rinf := (XX`Pinf.1^2 - XX`Pinf.2 - a*XX`Pinf.2^3 - b*XX`Pinf.2^4)^Power; // (y/x^2)^2 = (x^3 + a*x + b)/x^4 = 1/x + a*1/x^3 + b*1/x^4
        XX`Iinf := ideal< XX`Pinf | rinf >;
        XX`Ainf := quo< XX`Pinf | XX`Iinf >; 

        XX`P0inf := X`P0inf;
        r0inf := (XX`P0inf.1^2 - BaseRing(XX`P0inf).1^3 - a*BaseRing(XX`P0inf).1 - b)^Power;
        XX`I0inf := ideal< XX`P0inf | r0inf >;
        A0inf<y>:= quo< XX`P0inf | XX`I0inf >;
        XX`A0inf := A0inf;

        XX`H := New(H1OverP1);
        XX`H`kx := X`H`kx;
        XX`H`P := X`H`P; // The is the main point of this intrinsic
        rr := (XX`H`P.1^2 - XX`H`kx.1^3 - a*XX`H`kx.1 - b)^Power;
        XX`H`A := quo< XX`H`P | rr >;
        XX`H`r_gen := (XX`H`P.1^2 - XX`H`kx.1^3 - a*XX`H`kx.1 - b);

        XX`H`B0 := [ XX`H`A.1^i : i in [0..2*Power - 1] ];
        XX`H`Binf := [ (XX`H`A.1/XX`H`kx.1^2)^i : i in [0..2*Power - 1] ];

        XX`B0 := [ XX`A0.1^i : i in [0..2*Power - 1] ];
        XX`Binf := [ XX`Ainf.1^i : i in [0..2*Power - 1] ];

        // XX`OtherPowers := X`OtherPowers cat [ X ];
        // X`OtherPowers := [ XX ];
        XX`OtherPowers := X`OtherPowers;
        X`OtherPowers`Collection[Power] := XX;
    else
        // XX := X`OtherPowers[pos];
        // XX`OtherPowers := RemoveEntry(X`OtherPowers, pos) cat [ X ];
        XX := X`OtherPowers`Collection[Power];
    end if;
    return XX;
end intrinsic;

intrinsic LowerPower(X::CurveOverP1) -> CurveOverP1
    {}
    return ChangePower(X, -1);
end intrinsic;

intrinsic ChangePowerTo(X::CurveOverP1, n::RngIntElt) -> CurveOverP1
    {}
    return ChangePower(X, -X`Power + n);
end intrinsic;

intrinsic ProjectionDown(~X::CurveOverP1)
    {}
    if not X`Power in Keys(X`OtherPowers`CollectionProjections) then
        assert X`Power ne 1;
        XX := LowerPower(X);
        X`OtherPowers`CollectionProjections[X`Power] := ProjH(X`H, XX`H);
    end if;
end intrinsic;

intrinsic ProjectionDown(X::CurveOverP1) -> ProjectionBetweenH1
    {}
    ProjectionDown(~X);
    return X`OtherPowers`CollectionProjections[X`Power];
end intrinsic;

intrinsic GeneratorOfIdeal(X::CurveOverP1) -> RngMPolElt
    {}
    return (X`P0inf.1^2 - BaseRing(X`P0inf).1^3 - X`a*BaseRing(X`P0inf).1 - X`b);
end intrinsic;

// I am not sure if this is necessary. Maybe just return X?
intrinsic Copy(X::CurveOverP1) -> CurveOverP1
    {}
    XX := New(CurveOverP1);

    if IsAssigned(X,"BaseField") then
        XX`BaseField := X`BaseField;    
    end if;
    if IsAssigned(X,"a") then
        XX`a := X`a;    
    end if;
    if IsAssigned(X,"b") then
        XX`b := X`b;    
    end if;
    // if IsAssigned(X,"r") then
    //     XX`r := X`r;    
    // end if;
    if IsAssigned(X,"P0") then
        XX`P0 := X`P0;    
    end if;
    if IsAssigned(X,"I0") then
        XX`I0 := X`I0;    
    end if;
    if IsAssigned(X,"A0") then
        XX`A0 := X`A0;    
    end if;
    if IsAssigned(X,"B0") then
        XX`B0 := X`B0;    
    end if;
    if IsAssigned(X,"Pinf") then
        XX`Pinf := X`Pinf;    
    end if;
    if IsAssigned(X,"Iinf") then
        XX`Iinf := X`Iinf;    
    end if;
    if IsAssigned(X,"Ainf") then
        XX`Ainf := X`Ainf;    
    end if;
    if IsAssigned(X,"Binf") then
        XX`Binf := X`Binf;    
    end if;
    if IsAssigned(X,"P0inf") then
        XX`P0inf := X`P0inf;    
    end if;
    if IsAssigned(X,"I0inf") then
        XX`I0inf := X`I0inf;    
    end if;
    if IsAssigned(X,"A0inf") then
        XX`A0inf := X`A0inf;    
    end if;
    // if IsAssigned(X,"M") then
    //     XX`M := X`M;    
    // end if;
    if IsAssigned(X,"H") then
        XX`H := Copy(X`H);    
    end if;

    if IsAssigned(X,"Power") then
        XX`Power := X`Power;    
    end if;
    if IsAssigned(X,"OtherPowers") then
        XX`OtherPowers := X`OtherPowers;    
    end if;


    return XX;
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                    Printing                                    //
//                                                                //
////////////////////////////////////////////////////////////////////

intrinsic Print(X::CurveOverP1)
    {}
    require IsAssigned(X, "a") : "Non-elliptic curves are currently not supported";
    // printf "An (probably elliptic) curve, given by y^2 = x^3 + %o*x + %o", X`a, X`b;
    if X`Power eq 1 then
        printf "y^2 = x^3 + %o*x + %o", X`a, X`b;
    else
        printf "(y^2 = x^3 + %o*x + %o)^%o", X`a, X`b, X`Power;
    end if;
end intrinsic

////////////////////////////////////////////////////////////////////
//                                                                //
//                    Switching in the rings of H                 //
//                                                                //
////////////////////////////////////////////////////////////////////

intrinsic SwitchA0infAH(a::RngUPolResElt, X::CurveOverP1) -> RngMPolResElt
    {}
    return X`H`A!PolyToPolyRing(X`P0inf!a, X`H`P);
end intrinsic;

intrinsic SwitchA0infAH(a::RngMPolResElt, X::CurveOverP1) -> RngUPolResElt
    {}
    // return X`A0inf!X`P0inf!X`H`P!a; This does not work, since it turns yy into x, if there is no x in a...
    return X`A0inf!Evaluate(X`H`P!a, [X`P0inf.1]);
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                    Comparing                                   //
//                                                                //
////////////////////////////////////////////////////////////////////

// TODO: Change the data of curveP1, and then redo this!
intrinsic 'eq' (X::CurveOverP1, Y::CurveOverP1) -> BoolElt
    {}
    if IsAssigned(X, "a") and IsAssigned(Y, "a") then
        // X`A0inf cmpeq Y`A0inf;
        return (X`a eq Y`a) and (X`b eq Y`b) and X`Power eq Y`Power and X`A0inf cmpeq Y`A0inf;
    else
        error "Non-elliptic curves are currently not supported";
    end if;
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                        Basis Representation                    //
//                                                                //
////////////////////////////////////////////////////////////////////


/*
given
    - P = k[x,y]
        . y has the be the first variable!
    - I ideal of P
    - n such that 1,...,y^n-1 is a k[x] basis of P/I
        . this is not tested
    - a in P/I, given in P
return
    - coord such that 1 = sum coord[i] y^{i-1}
The function is the inbuild Coefficients(NormalForm(a, I), 1)
    . 1 means that y is the first variable of P
*/
intrinsic StandardBasisRepresentation(a::RngMPolElt, n::RngIntElt, P::RngMPol, I::RngMPol) -> SeqEnum
    {}
    coord := Coefficients(NormalForm(a, I), 1);
    coord := coord cat [ 0 : _ in [1..n - #coord]];
    return coord;
end intrinsic;

intrinsic StandardBasisRepresentation(a::RngMPolResElt, n::RngIntElt, P::RngMPol, I::RngMPol) -> SeqEnum
    {}
    return StandardBasisRepresentation(P!a, n, P, I);
end intrinsic;

intrinsic StandardBasisRepresentation(a::RngMPolResElt, n::RngIntElt : kt := false) -> SeqEnum
    {}
    coord := Coefficients(a, 1);
    coord := coord cat [ 0 : _ in [1..n - #coord]];
    if not Type(kt) eq  BoolElt then
        coord := [ Evaluate(c, [0, kt.1]) : c in coord ];
    end if;
    return coord;
end intrinsic;

intrinsic BasisRepToElt(coeffs::SeqEnum, A::RngMPolRes) -> RngMPolRes
    {}
    coeffs2 := coeffs;
    if Type(coeffs[1]) eq RngUPolElt then
        coeffs2 := [ Evaluate(c, A.2) : c in coeffs ];
    end if;
    return seq_to_elt(coeffs2, [A.1^i : i in [0..#coeffs-1]]);
end intrinsic;


/*
Given
    - P, I, n as above
    - B a list of Polynomials in P such that B is also a k[x]-basis of P/I
        . This is tested!
Return
    - A k[x]-matrix M such that B = (1,...,y^n-1)*M
TODO
    - ensure that M is a k[x]-matrix, not a k[y,x]-matrix (is that necessary?)
*/
intrinsic StandardBasisChangeMatrix(n::RngIntElt, P::RngMPol, I::RngMPol, B::SeqEnum) -> AlgMatElt
    {}
    return Transpose(Matrix(P,[StandardBasisRepresentation(B[i],n,P,I) : i in [1..#B]]));
end intrinsic;

/*
    - P, I, n as above
    - B1, B2 two bases as above
Return
    - M such that B2 = B1*M;
*/
intrinsic BasisChangeMatrix(n::RngIntElt, P::RngMPol, I::RngMPol, B1::SeqEnum, B2::SeqEnum) -> AlgMatElt
    {}
    return StandardBasisChangeMatrix(n,P,I,B1)^-1*StandardBasisChangeMatrix(n,P,I,B2);
end intrinsic;


////////////////////////////////////////////////////////////////////
//                                                                //
//                    Checking                                    //
//                                                                //
////////////////////////////////////////////////////////////////////

/*
Given a cover $U$, check if U really cover the whole of X
U[1] has to cover Uinf, and U[2] has to cover U0.

U[2] = [c1,...,cn] covers U0 <=> 1 in <c1,...,cn>_A0
same for inf
*/
intrinsic CheckCover(X::CurveOverP1, U::List) -> BoolElt
    {}
    // return true; // Why do I do this???
    for i in [1,2] do
        for u in U[i] do
            if not PolyInAi(u, X, i) then
                u;
                return false;
            end if;
        end for;
    end for;
    tb := GetTraceback();
    SetTraceback(false);
    try
        ret := X`Pinf!1 in ( ideal< X`Pinf | ShiftCoverIntoAinf(U, X)[1] > + X`Iinf );
        ret and:= X`P0!1 in ( ideal< X`P0 | ShiftCoverIntoA0(U, X)[2] > + X`I0 );
    catch e
        ret := false;
    end try;
    SetTraceback(tb);
    return ret;
end intrinsic;

intrinsic CheckCover(X::CurveOverP1, U::List, R::Rng) -> BoolElt
    {}
    // return true;
    if CompareRings(R, X`A0inf) then
        return CheckCover(X, U);
    elif CompareRings(R, X`A0) then
        ret := X`P0.2 in Radical( ideal< X`P0 | U[1] > + X`I0 );
        ret and:= X`P0!1 in ( ideal< X`P0 | U[2] > + X`I0 );
        return ret;
    elif CompareRings(R, X`Ainf) then
        ret := X`Pinf!1 in ( ideal< X`Pinf | U[1] > + X`Iinf );
        ret and:= X`Pinf.2 in Radical( ideal< X`Pinf | U[2] > + X`Iinf );
        return ret;
    end if;
    return false;
end intrinsic;

intrinsic CheckCurve(X::CurveOverP1) -> BoolElt
    {}
    return true; // Since I change 'eq' for curves, this became useless...
    tb := GetTraceback();
    try
        ret := X eq CreateEllipticCurveOverP1(X`BaseField, X`a, X`b : Power := X`Power);
        SetTraceback(tb);
        return ret;
    catch e
        SetTraceback(tb);
        return false;
    end try;
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                    Standard Cover                              //
//                                                                //
////////////////////////////////////////////////////////////////////

intrinsic StandardCover(X::CurveOverP1) -> List
    {}
    return [* [X`A0inf!1], [X`A0inf!1] *];
end intrinsic;

intrinsic IsStandardCover(X::CurveOverP1, U::List) -> BoolElt
    {}
    tb := GetTraceback();
    try
        ret := U eq StandardCover(X);
        SetTraceback(tb);
        return ret;
    catch e
        SetTraceback(tb);
        return false;
    end try;
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                    Refinement                                  //
//                                                                //
////////////////////////////////////////////////////////////////////

/*
if k < 0, return U[1][-k], else U[2][k]
have i already done this???
*/
function generator_PIS(U,k)
    if k lt 0 then
        return U[1][-k];
    else
        return U[2][k];
    end if;
end function;

// What does it mean for a cover V to be a refinement of U???

/*
Given:
    - A curve X,
    - Two cover U,V of X, where V is a refinement of U
    - a 'refinement-map' sigma,
Check
    - if sigma is really a refiment map:
        . sigma contains two list, sigma = [* sigma1, sigma 2 *]
        . sigma1 deals with Uinf, sigma2 deals with U0
        . the first sigma11 entry of sigma1 deals with the first entry of V[1]
        . sigma11 = [* sigma111, sigma112 *]
        . sigma111 is an integer such that V[1][1] subset U[sigma111] (with the usual reading of positve / negative values...)
        . we have V[1][1] = U[sigma111]*sigma112
        . the same for the rest of the values...
    - we check if this condition is really satisfied...
TODO:
    - right now I assume that sigma1k1 is always negative, and sigma2k1 is always positive
        . this means that the subsets of U0 are only contained in subsets of U0, and the same for Uinf
    - The more general case has to be also considered...
        . I am not really sure if that is really the case, therefore I dont do that for now...
*/
intrinsic CheckRefinement(X::CurveOverP1, U::List, V::List, sigma::List) -> BoolElt
    {}
    ret := true;
    ret := (#V[1] eq #sigma[1]) and (#V[2] eq #sigma[2]);
    if ret then
        for i in [1,2] do
            for j in [1..#V[i]] do
                ret := ret and V[i][j] eq generator_PIS(U,sigma[i][j][1])*sigma[i][j][2];
                // see the TODO...
            end for;
        end for;
    end if;
    return ret;
end intrinsic;

/*
Given
    - a curve X
    - two covers U,V of X
return
    - W a common refinement of U and V
    - sigWU, which is a refinement map from W to U
    - sigWV, which is a refinement map from W to V
*/
intrinsic CommonRefinement(X::CurveOverP1, U::List, V::List) -> List, List, List
    {}
    W := [* [],[] *];
    sigWU := [* [* *], [* *] *];
    sigWV := [* [* *], [* *] *];
    for i in [1, 2] do
        for j in [1..#U[i]] do
            for k in [1..#V[i]] do
                Append(~W[i], U[i][j]*V[i][k]);
                Append(~sigWU[i], [* (2*i-3)*j, V[i][k] *]);
                Append(~sigWV[i], [* (2*i-3)*k, U[i][j] *]);
                // 2*i-3 is -1 for i = 1 and 1 for i = 2;
            end for;            
        end for;
    end for;
    assert3 CheckRefinement(X,U,W,sigWU);
    assert3 CheckRefinement(X,V,W,sigWV);
    return W, sigWU, sigWV;
end intrinsic;

function preset_element(a, L)
    return [ [* a, l *] : l in L ];
end function;

/*
Given:
    - sig, which is a refinement map from U to V
    - tau, which is a refinement map from V to W
Return
    - the refinement map from U to W
*/
intrinsic CombineRefinementMaps(sig::List, tau::List) -> List
    {}
    combined_map := [* [**], [**] *];
    for i in [1, 2] do
        for j in [1..#tau[i]] do
            tauij1 := tau[i][j][1];
            combined_map[i][j] := [* GetDenominator(sig, tauij1)[1], tau[i][j][2]*GetDenominator(sig, tauij1)[2] *];
        end for;
    end for;
    return combined_map;
end intrinsic;

intrinsic TrivialRefinement(X::CurveOverP1, U::List) -> List
    {}
    sig := [* [**], [**] *];
    for i in [1, 2] do
        for j in [1..#U[i]] do
            sig[i][j] := [* (2*i - 3)*j, X`A0inf!1 *];
            // (2*i - 3) is -1 for i = 1, and 1 for i = 2
        end for;
    end for;
    return sig;
end intrinsic;

/*
Given a SeqEnum of Covers, calculate a common refinement, and the corresponding refinement maps of all of them
*/
intrinsic CommonRefinement(X::CurveOverP1, Ui::SeqEnum) -> List, SeqEnum
    {}
    U := Ui[1];
    sig_i := [ TrivialRefinement(X, U) ];
    for i in [2..#Ui] do
        U, tau1, tau2 := CommonRefinement(X, U, Ui[i]);
        sig_i := [ CombineRefinementMaps(sig, tau1) : sig in sig_i ];
        Append(~sig_i, tau2);
    end for;
    if GetAssertions() ge 2 then
        for i in [1..#Ui] do
            assert CheckRefinement(X, Ui[i], U, sig_i[i]);
        end for;
    end if;
    return U, sig_i;
end intrinsic;

// given any cover U of X, interpret it as a refinement of the standard cover
/*
Test:
X := CreateEllipticCurveOverP1(Rationals(),1,1);
kx<x> := BaseRing(X`A0inf);
A<y> := X`A0inf;
b1 := (1 + y/x^2 + 1/x); b2 := (1 - y/x^2 - 1/x); c1 := (1+y); c2 := (1-y); V := [* [b1,b2],[c1,c2] *];
a1 := (1 + y^2/x^4 + 1/x^3); a2 := 1 - y^2/x^4 - 1/x^3; d1 := x*c1; d2 := x*c2; d3 := x + 1; U := [* [a1,a2], [d1,d2,d3] *];

RefinementOfStandardCover(X, U);
*/
intrinsic RefinementOfStandardCover(X::CurveOverP1, U::List) -> List
    {}
    sigma := [* preset_element(-1, U[1]), preset_element(1,U[2]) *];
    assert3 CheckRefinement(X, StandardCover(X), U, sigma);
    return sigma;
end intrinsic;

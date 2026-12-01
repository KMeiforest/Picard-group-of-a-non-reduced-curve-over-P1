// This is probably not necessary

// declare type DivisorIdealBasis;

// declare attributes DivisorIdealBasis:
//     Parent,
//     I0,
//     Iinf,
//     I0inv,
//     Iinfinv,
//     Mtrafo;

// ////////////////////////////////////////////////////////////////////
// //                                                                //
// //                    Reduction                                   //
// //                                                                //
// ////////////////////////////////////////////////////////////////////



function calculate_basis_ideal(I, kt, B, p)
    // {}
    gens := [ I!g : g in Generators(PreimageIdeal(I)) | not (g in DivisorIdeal(I))]; 
    // I still dont understand why 'Generators(I)' does not does this.. Magma stores them,
    // since this is outputted as "Generating Basis" when printing I...
    M := Matrix([ [ Evaluate(f, [0, kt.1]) : f in StandardBasisRepresentation(g*b, 2*p)] : b in B, g in gens]);
    H := HermiteForm(M);
    RemoveZeroRows(~H);
    assert2 Rank(H) eq 2*p;
    return H;
end function;

// make this a function after testing,...
function calculate_basis_inverse_ideal(A, I, kt, p)
    // {make this a function}
    H := I[1];
    denom := I[2];
    // first: find a regular element in I:
    J := Radical(DivisorIdeal(A));
    P := PreimageRing(A);
    for i in [1..2*p] do
        // coord := [ H[i,j] : j in Ncols(H) ]; // the i-th line, there should be a way to do this cleaner...
        coord := Eltseq(H[i]);
        omega := BasisRepToElt(coord, A);
        // if not IsNilpotent(omega) then
        if not P!omega in J then
            break;
        end if;
    end for;

    // now we want to calculate (omega*A : I) = cap (omega*A : omega_i * A)
    M := Transpose(RepMat(kt, omega, 2*p, A));
    basis_colon_ideal := [];
    for i in [1..2*p] do
        coord_i := Eltseq(H[i]);
        omega_i := BasisRepToElt(coord_i, A);
        M_i := Transpose(RepMat(kt, omega_i, 2*p, A));
        Append(~basis_colon_ideal, PreimageRowSpace(M_i, M)); // This is a basis of (omega*A : omega_i * A)
        // test
        BB := basis_colon_ideal[i];
        for j in [1..2*p] do
            assert3 BasisRepToElt(Eltseq(BB[j]), A)*omega in A;
        end for;
    end for;

    // Now the intersection
    RS := RowSpace(basis_colon_ideal[1]);
    for i in [2..2*p] do
        RS := RS meet RowSpace(basis_colon_ideal[i]);
    end for;
    // &meet basis_colon_ideal somehow does not work...
    Full_Basis_Colon_ideal := Matrix(Basis(RS));

    // Now I need to multiply with denom:
    Basis_inverse := Full_Basis_Colon_ideal*RepMat(kt, denom , 2*p, A);
    Basis_inverse := HermiteForm(Basis_inverse);
    ret := [* Basis_inverse, omega *];  // omega is the denominator...
    assert3 TestInverseFractionalIdealBasisRep(ret, I);
    return ret;
end function;

intrinsic CalculateBasisP0inf(~point::ECPoint)
    {};
    EC := point`Parent;
    X := EC`X;
    p := X`Power;
    assert2 p gt 1;
    I0 := point`P0[1];
    Iinf := point`Pinf[1];
    kt := PolynomialRing(CoefficientRing(I0));

    point`BasisP0 := [*calculate_basis_ideal(I0, kt, X`B0, p), point`P0[2]*];
    // the second entry is the denominator..
    point`BasisPinf := [*calculate_basis_ideal(Iinf, kt, X`Binf, p), point`Pinf[2]*];
    // test:
    for i in [1..Nrows(point`BasisP0[1])] do
        assert3 BasisRepToElt(Eltseq(point`BasisP0[1][i]), EC`R0) in I0;
    end for;
    for i in [1..Nrows(point`BasisPinf[1])] do
        assert3 BasisRepToElt(Eltseq(point`BasisPinf[1][i]), EC`RRinf) in Iinf;
    end for;
    // Now to calculate the inverse of P0inf
    
    point`BasisP0inv := calculate_basis_inverse_ideal(EC`R0, point`BasisP0, kt, p);
    // also has the denominator in the second entry
    // test, that P0*P0^-1 subset R0:
    // for i,j in [1..2*p] do
    //     ai := BasisRepToElt(Eltseq(point`BasisP0[1][i]), EC`R0);
    //     bj := BasisRepToElt(Eltseq(point`BasisP0inv[1][j]), EC`R0);
    //     assert3 ai*bj in ideal< EC`R0 | point`BasisP0[2]*point`BasisP0inv[2] >;
    // end for;

    point`BasisPinfinv := calculate_basis_inverse_ideal(EC`RRinf, point`BasisPinf, kt, p);
    // also has the denominator in the second entry
    // test, that P0*P0^-1 subset R0:
    // for i,j in [1..2*p] do
    //     ai := BasisRepToElt(Eltseq(point`BasisPinf[1][i]), EC`RRinf);
    //     bj := BasisRepToElt(Eltseq(point`BasisPinfinv[1][j]), EC`RRinf);
    //     assert3 ai*bj in ideal< EC`RRinf | point`BasisPinf[2]*point`BasisPinfinv[2] >;
    // end for;


    if IsFinite(EC`k) then
        point`BasisP0[1] := Reduce(point`BasisP0[1]);
        point`BasisP0inv[1] := Reduce(point`BasisP0inv[1]);
        point`BasisPinf[1] := Reduce(point`BasisPinf[1]);
        point`BasisPinfinv[1] := Reduce(point`BasisPinfinv[1]);
    end if;
end intrinsic;

// Calculate M \in k[x,x^-1], such that BP0 = BPinf * M
intrinsic TransformationMatrix(~point::ECPoint)
    {}
    EC := point`Parent;
    X := EC`X;
    p := X`Power;

    BP0 := [ BasisRepToElt(Eltseq(point`BasisP0[1][i]), EC`R0) : i in [1..Nrows(point`BasisP0[1])] ];
    BPinf := [ BasisRepToElt(Eltseq(point`BasisPinf[1][i]), EC`RRinf) : i in [1..Nrows(point`BasisPinf[1])] ];
    BP0 := ShiftPolyFromA0(BP0, X);
    BPinf := ShiftPolyFromAinf(BPinf, X);


    d0 := ShiftPolyFromA0(point`BasisP0[2], X);
    dinf := ShiftPolyFromAinf(point`BasisPinf[2], X);
    tBP0 := [ b*dinf : b in BP0 ]; // Crosswise!
    tBPinf := [ b*d0 : b in BPinf ]; // Crosswise!

    // now find a matrix such that tBP0 = tBPinf * M

    // shift tBPinf into Ainf
    tBPinf_in_inf, ninf := ShiftPolyIntoAinf(tBPinf, X);
    tBP0_in_inf, n0 := ShiftPolyIntoAinf(tBP0, X);

    // // test, take out probably
    // if GetAssertions() ge 3 then
    //     I := ideal<EC`RRinf | tBPinf_in_inf >;
    //     for b in tBP0_in_inf do
    //         assert b in I;
    //     end for;
    // end if;

    // Now into a matrix:
    
    kt := PolynomialRing(EC`k);
    Minf := Matrix([ [ Evaluate(f, [0, kt.1]) : f in StandardBasisRepresentation(b, 2*p)] : b in tBPinf_in_inf]);
    M0 := Matrix([ [ Evaluate(f, [0, kt.1]) : f in StandardBasisRepresentation(b, 2*p)] : b in tBP0_in_inf]);

    HMinf := HermiteForm(Minf);
    pow := &+[FactorPolynomialVariablePower(HMinf[i,i]) : i in [1..Nrows(HMinf)]];
    // See the Diss on why this is the power we need to check if M0[i] is in the k[x,x^-1]-RowSpace

    for i in [1..Nrows(M0)] do
        assert2 M0[i]*kt.1^pow in RowSpace(Minf); // Careful: This is to hard a constriction. 
    end for;

    tMtrafo := Matrix([Solution(Minf, M0[i]*kt.1^pow) : i in [1..Nrows(M0)]]);
    assert3 M0*kt.1^pow eq tMtrafo*Minf;

    ktt := RationalFunctionField(EC`k);
    Mtrafo := Matrix([ InvertLaurentPolynomial(CoerseList(ktt, Eltseq(r))) : r in Rows(tMtrafo) ]);
    Mtrafo *:= ktt.1^-(-pow + ninf - n0);

    assert2 tBP0 eq FamilyMultiplication(tBPinf, Transpose(Mtrafo));

    // test, remove probably:
    // could be cleaner, but whatever...
    MMtrafo := Matrix([CoerseList( X`A0inf, Eltseq(r) ) : r in Rows(Mtrafo)]);
    L1 := [* FractionSetDenum(X`A0inf, b, [d0], [1]) : b in BP0 *];
    L2 := [* FractionSetDenum(X`A0inf, b, [dinf], [1]) : b in BPinf *];
    for i in [1..#L1] do
        u := X`A0inf!0;
        for j in [1..#L2] do
            u +:= L2[j] * MMtrafo[i,j];
        end for;
        assert2 u eq L1[i];
    end for;

    point`Mtrafo := Mtrafo;
end intrinsic;

intrinsic ElementInI0inf(point::ECPoint) -> .
    {}
    EC := point`Parent;
    X := EC`X;
    p := X`Power;
    M := Transpose(point`Mtrafo);
    kt := PolynomialRing(EC`k);

    PP,QQ,rr := DiagonaliseMatrixHazewinkel(M);

    P := Matrix( [CoerseList(kt, InvertLaurentPolynomial(Eltseq(r))) : r in Rows(PP)] );
    Q := QQ;

    B0 := Transpose(Q)*point`BasisP0[1];
    Binf := Transpose(P^-1)*point`BasisPinf[1];

    BB0 := ShiftPolyFromA0([BasisRepToElt(Eltseq(r), EC`R0) : r in Rows(B0) ], X);
    BBinf := ShiftPolyFromAinf([BasisRepToElt(Eltseq(r), EC`RRinf) : r in Rows(Binf) ], X);
    d0 := ShiftPolyFromA0(point`BasisP0[2], X);
    dinf := ShiftPolyFromAinf(point`BasisPinf[2], X);

    // test, remove probably
    for i in [1..#rr] do
        assert3 BBinf[i]*BaseRing(X`A0inf).1^rr[i]*d0 eq dinf*BB0[i]; 
    end for;

    // find the last entry of BBinf that is not nilpotent
    pos := Max([ i : i in [1..#BBinf] | BBinf[i]^p ne 0 ]);

    // // test..., remove!!!
    // if not &and[ BBinf[i]^p ne 0 : i in [1..#BBinf] ] then
    //     error "this is annoying, but not breaking...";
    // end if;

    r := rr[pos];
    f0 := FractionSetDenum(X`A0inf, BB0[pos], [d0], [1]);
    finf := FractionSetDenum(X`A0inf, BBinf[pos], [dinf], [1]);

    assert3 ShiftFractionIntoA0(f0, X)`Numerator in BasisRepToFractionalIdeal(point`BasisP0)[1];
    // assert f0 eq finf;
    return f0, finf, r;
end intrinsic;

intrinsic InverseIdealsAfterMultiplication(point::ECPoint) -> Mtrx, Mtrx
    {}
    EC := point`Parent;
    X := EC`X;
    p := X`Power;
    kt := PolynomialRing(EC`k);

    f0, finf, r := ElementInI0inf(point);

    // Step 1: Calculate f0*I0inv, which should be a integral ideal

    // Old way, wrong?
    // M0 := Transpose(RepMat(kt, ShiftFractionIntoA0(f0, X)`Numerator, 2*p, EC`R0));
    // I0invnew := M0*point`BasisP0inv[1];

    M0 := RepMat(kt, ShiftFractionIntoA0(f0, X)`Numerator, 2*p, EC`R0); // ????
    I0invnew := point`BasisP0inv[1]*M0;
    d0 := point`BasisP0[2] * point`BasisP0inv[2]; // The denominator
    assert3 point`BasisP0[2] eq ShiftFractionIntoA0(f0, X)`Denominators[1];

    // test...
    Itest := ideal< EC`R0 | d0 >;
    assert3 TestInverseFractionalIdealBasisRep(point);
    for i in [1..2*p] do
        assert3 BasisRepToElt(Eltseq(I0invnew[i]), EC`R0) in Itest;
    end for;

    // We have to divise d0 out...
    Md0 := Transpose(RepMat(kt, d0, 2*p, EC`R0));
    // Calculate I, such that I0invnew = Md*IIinv
    S0 := Solution(Transpose(Md0), I0invnew);
    // I0invnew eq S*Transpose(Md0);
    // Transpose(I0invnew) eq Md0*Transpose(S);

    // test:
    Iold := ideal< EC`R0 | [BasisRepToElt(Eltseq(r), EC`R0) : r in Rows(I0invnew)]>;
    Inew := ideal< EC`R0 | [BasisRepToElt(Eltseq(r), EC`R0)*d0 : r in Rows(S0)]>;
    assert3 Iold eq Inew; // I am not really sure why we have to use S and not Transpose(S), but whatever...
    // S0 is now the basis of f0`I0inv



    // Step 2: Calculate f0*Iinfinv, which should be a interal ideal...
    // f0 = finf*x^r
    assert3 f0 eq finf*X`A0inf!BaseRing(X`A0inf).1^r;

    // Old way, wrong?
    // Minf := Transpose(RepMat(kt, ShiftFractionIntoAinf(finf, X)`Numerator, 2*p, EC`RRinf));
    // if r lt 0 then
    //     Minf *:= kt.1^r;
    // end if;
    // Iinfinvnew := Minf*point`BasisPinfinv[1];

    Minf := RepMat(kt, ShiftFractionIntoAinf(finf, X)`Numerator, 2*p, EC`RRinf);
    // if r lt 0 then
    //     Minf *:= kt.1^-r;
    // end if;
    Iinfinvnew := point`BasisPinfinv[1]*Minf;

    dinf := point`BasisPinf[2] * point`BasisPinfinv[2]; // The denominator
    if r gt 0 then // Why is the necessary? What is happening?
        Iinfinvnew *:= kt.1^r;
        dinf *:= EC`RRinf.2^r;
    end if;
    // test...
    Itest := ideal< EC`RRinf | dinf >;
    for i in [1..2*p] do
        assert3 BasisRepToElt(Eltseq(Iinfinvnew[i]), EC`RRinf) in Itest;
    end for;

    // We have to divise d0 out...
    Mdinf := Transpose(RepMat(kt, dinf, 2*p, EC`RRinf));
    Sinf := Solution(Transpose(Mdinf), Iinfinvnew);

    // test
    Iold := ideal< EC`RRinf | [BasisRepToElt(Eltseq(r), EC`RRinf) : r in Rows(Iinfinvnew)]>;
    Inew := ideal< EC`RRinf | [BasisRepToElt(Eltseq(r), EC`RRinf)*dinf : r in Rows(Sinf)]>;
    assert3 Iold eq Inew; // I am not really sure why we have to use S and not Transpose(S), but whatever...
    // Sinf is now the basis of f0`Iinfinv

    return S0, Sinf, r;
end intrinsic;

intrinsic CompareFractionalIdeals(I1::List, I2::List) -> BoolElt
    {}
    return I1[1]*PrincipalIdeal(I2[2]) eq I2[1]*PrincipalIdeal(I1[2]);
end intrinsic;

intrinsic CompareFractionalIdealsBasisRep(I1::List, I2::List) -> BoolElt
    {}
    return CompareFractionalIdeals(BasisRepToFractionalIdeal(I1), BasisRepToFractionalIdeal(I2));
end intrinsic;

intrinsic MultiplyFractionalIdeals(I::List, a::FractionElt) -> List
    {}
    return [* I[1]*PrincipalIdeal(a`Numerator), I[2]*TotalDenominator(a) *];
end intrinsic;

intrinsic MultiplyFractionalIdeals(I1::List, I2::List) -> List
    {}
    return [* I1[1]*I2[1], I1[2]*I2[2] *];
end intrinsic;

intrinsic PowerFractionalIdeals(I::List, n::RngIntElt) -> List
    {}
    return [* I[1]^n, I[2]^n *];
end intrinsic;

intrinsic BasisRepToFractionalIdeal(I::List) -> List
    {}
    return [* ideal< Parent(I[2]) | [BasisRepToElt(Eltseq(r), Parent(I[2])) : r in Rows(I[1])]>, I[2] *];
end intrinsic;

intrinsic TestInverseFractionalIdeal(I1::List, I2::List) -> BoolElt
    {}
    I := MultiplyFractionalIdeals(I1, I2);
    return I[1] eq PrincipalIdeal(I[2]);
end intrinsic;

intrinsic TestInverseFractionalIdealBasisRep(I1::List, I2::List) -> BoolElt
    {}
    return TestInverseFractionalIdeal(BasisRepToFractionalIdeal(I1), BasisRepToFractionalIdeal(I2));
end intrinsic;

intrinsic TestInverseFractionalIdealBasisRep(point::ECPoint) -> BoolElt
    {}
    ret := TestInverseFractionalIdealBasisRep(point`BasisP0, point`BasisP0inv);
    ret and:= TestInverseFractionalIdealBasisRep(point`BasisPinf, point`BasisPinfinv);
    return ret;
end intrinsic;

/*
Given:
    - a Divisor point (in Ideal Basis Represenation)
Return
    - an effective Divisor qoint (in ideal Basis Representation)
    - an integer r
    - fractions f0, finf
Such that
    - f0 = finf*x^r
    - point = qoint + r*Dinf + Div(f0)
*/
intrinsic ElementaryReduction(point::ECPoint) -> ECPoint, FractionElt, FractionElt, RngIntElt
    {}
    EC := point`Parent;
    X := EC`X;
    p := X`Power;
    kt := PolynomialRing(EC`k);
    TransformationMatrix(~point);


    // S0, Sinf, r, f0, finf := InverseIdealsAfterMultiplication(point);
    S0, Sinf, r := InverseIdealsAfterMultiplication(point);
    
    if IsFinite(EC`k) then
        S0 := Reduce(S0);
        Sinf := Reduce(Sinf);
    end if;

    // assert3 f0 eq finf * X`A0inf!BaseRing(X`A0inf).1^r;
    // ff0 := ShiftFractionIntoA0(f0, X);
    // ffinf := ShiftFractionIntoAinf(finf, X);

    I0inv := [* S0, EC`R0!1 *];
    I0 := calculate_basis_inverse_ideal(EC`R0, I0inv, kt, p);

    if IsFinite(EC`k) then
        I0[1] := Reduce(I0[1]);
    end if;

    Iinfinv := [* Sinf, EC`RRinf!1 *];
    Iinf := calculate_basis_inverse_ideal(EC`RRinf, Iinfinv, kt, p);

    if IsFinite(EC`k) then
        Iinf[1] := Reduce(Iinf[1]);
    end if;


    // This come up quite often... I should write a function for this... done that
    // II0 := ideal< EC`R0 | [BasisRepToElt(Eltseq(r), EC`R0) : r in Rows(I0[1])]>;
    // ktt := RationalFunctionField(EC`k);
    // IIinf := ideal< EC`RRinf | [BasisRepToElt(InvertLaurentPolynomial(CoerseList(ktt,Eltseq(r))), EC`RRinf) : r in Rows(Sinf)]>;
    // IIinf := ideal< EC`RRinf | [BasisRepToElt(Eltseq(r), EC`RRinf) : r in Rows(Iinf[1])]>;

    // assert2 CompareFractionalIdeals(MultiplyFractionalIdeals(BasisRepToFractionalIdeal(I0), ff0), BasisRepToFractionalIdeal(point`BasisP0));
    // assert2 CompareFractionalIdeals(MultiplyFractionalIdeals(BasisRepToFractionalIdeal(Iinf), ffinf), BasisRepToFractionalIdeal(point`BasisPinf));
    
    qoint := New(ECPoint);
    qoint`Parent := EC;
    qoint`BasisP0 := I0;
    qoint`BasisP0inv := I0inv;
    qoint`BasisPinf := Iinf;
    qoint`BasisPinfinv := Iinfinv;

    return qoint, r;
end intrinsic;

function multiply_ideals_basis_reprentation(I1, I2, A)
    J1 := I1[1];
    J2 := I2[1];

    kt := Parent(J1[1,1]);
    n := Nrows(J1);

    B := [];
    for r in Rows(J2) do
        a := BasisRepToElt(Eltseq(r), A);
        M := RepMat(kt, a, n, A);
        Append(~B, J1*M);
    end for;

    JJ := VerticalJoin(B);
    J := HermiteForm(JJ);
    RemoveZeroRows(~J);

    if IsFinite(BaseRing(kt)) then
        J := Reduce(J);
    end if;

    I := [* J, I1[2]*I2[2] *];
    assert2 CompareFractionalIdeals(BasisRepToFractionalIdeal(I), MultiplyFractionalIdeals(BasisRepToFractionalIdeal(I1),BasisRepToFractionalIdeal(I2)));
    return I;
end function;

/*
Given
    - Divisors point1, point2 in Ideal basis Representation
Return
    - qoint = point1 + point2 in ideal basis Representation
(Adding of the Divisors is multiplication of the corresponding ideals...)
*/
intrinsic AddDivisorsIdealRepresentation(point1::ECPoint, point2::ECPoint) -> ECPoint
    {}
    EC := point1`Parent;
    qoint := New(ECPoint);
    qoint`Parent := EC;
    qoint`BasisP0 := multiply_ideals_basis_reprentation(point1`BasisP0, point2`BasisP0, EC`R0);
    qoint`BasisP0inv := multiply_ideals_basis_reprentation(point1`BasisP0inv, point2`BasisP0inv, EC`R0);
    qoint`BasisPinf := multiply_ideals_basis_reprentation(point1`BasisPinf, point2`BasisPinf, EC`RRinf);
    qoint`BasisPinfinv := multiply_ideals_basis_reprentation(point1`BasisPinfinv, point2`BasisPinfinv, EC`RRinf);

    return qoint;
end intrinsic;

intrinsic UnitDivisorBasisRep(EC::EllipticCurveWithData) -> ECPoint
    {}
    point := New(ECPoint);
    point`Parent := EC;
    M := IdentityMatrix(PolynomialRing(EC`k), 2*EC`X`Power);
    point`BasisP0 := [* M, EC`R0!1 *];
    point`BasisP0inv := [* M, EC`R0!1 *];
    point`BasisPinf := [* M, EC`RRinf!1 *];
    point`BasisPinfinv := [* M, EC`RRinf!1 *];
    return point;
end intrinsic;

intrinsic InvertBasisRep(~point::ECPoint)
    {}
    BP0 := point`BasisP0;
    BPinf := point`BasisPinf;
    point`BasisP0 := point`BasisP0inv;
    point`BasisP0inv := BP0;
    point`BasisPinf := point`BasisPinfinv;
    point`BasisPinfinv := BPinf;
end intrinsic;

intrinsic InvertBasisRep(point::ECPoint) -> ECPoint
    {}
    qoint := New(ECPoint);
    qoint`Parent := point`Parent;
    qoint`BasisP0 := point`BasisP0inv;
    qoint`BasisP0inv := point`BasisP0;
    qoint`BasisPinf := point`BasisPinfinv;
    qoint`BasisPinfinv := point`BasisPinf;
    return qoint;
end intrinsic;

/*
Given
    - a Divisor point (in ideal representation)
    - an integer n
Return
    - an effective Divisor qoint (in ideal Representation)
    - Fractions f0, finf
    - an integer r
Such that
    - f0 = finf*x^r
    - n*point = qoint + r*Dinf + Div(f0)
*/
intrinsic DivisorReduction(point::ECPoint, n::RngIntElt) -> ECPoint, RngIntElt
    {}
    EC := point`Parent;
    X := EC`X;
    assert n ne 0;
    r := 0;
    // f0 := NumberToFraction(EC`X`A0inf!1);
    // f0i := NumberToFraction(EC`X`A0inf!1);
    // finf := NumberToFraction(EC`X`A0inf!1);
    // finfi := NumberToFraction(EC`X`A0inf!1);
    ri := 0;

    CalculateBasisP0inf(~point);
    if n lt 0 then
        n := -n;
        Dpow := InvertBasisRep(point);
    else
        Dpow := point;
    end if;
    binary := IntegerToSequence(n, 2);


    // Dpow, ff0i, ffinfi, rri := ElementaryReduction(Dpow);
    Dpow, rri := ElementaryReduction(Dpow);
    ri +:= rri;
    // f0i *:= ff0i;
    // finfi *:= ffinfi;
    qoint := UnitDivisorBasisRep(EC);
    /*
    After each step we should have:
    qoint = (sum_j=0^i 2^binary[j])*point + r*Dinf + Div(f0)
    */
    for i in [0..#binary-1] do
        if binary[i+1] eq 1 then
            qoint := AddDivisorsIdealRepresentation(qoint, Dpow);
            // qoint, g0i, ginfi, si:= ElementaryReduction(qoint);
            qoint, si:= ElementaryReduction(qoint);
            r +:= si + ri;
            // f0 *:= g0i * f0i;
            // finf *:= ginfi * finfi;
        end if;

        /*
        After each step we should have:
        Dpow = 2^i*point - ri*Dinf - Div(f0i)
        */
        if i+1 ne #binary then
            Dpow := AddDivisorsIdealRepresentation(Dpow, Dpow);
            ri *:= 2;
            // f0i := f0i^2;
            // finfi := finfi^2;
            Dpow, rri := ElementaryReduction(Dpow);
            // Dpow, ff0i, ffinfi, rri := ElementaryReduction(Dpow);
            ri +:= rri;
            // f0i *:= ff0i;
            // finfi *:= ffinfi;
        end if;
    end for;
    // Test
    // if GetAssertions() ge 2 then
    //     assert3 f0 eq finf * X`A0inf!BaseRing(X`A0inf).1^r;
    //     I01 := PowerFractionalIdeals(BasisRepToFractionalIdeal(point`BasisP0), n);
    //     ff0 := ShiftFractionIntoA0(f0, EC`X);
    //     I02 := MultiplyFractionalIdeals(BasisRepToFractionalIdeal(qoint`BasisP0), ff0);
    //     assert2 CompareFractionalIdeals(I01, I02);

    //     Iinf1 := PowerFractionalIdeals(BasisRepToFractionalIdeal(point`BasisPinf), n);
    //     ffinf := ShiftFractionIntoAinf(finf, EC`X);
    //     Iinf2 := MultiplyFractionalIdeals(BasisRepToFractionalIdeal(qoint`BasisPinf), ffinf);
    //     assert2 CompareFractionalIdeals(Iinf1, Iinf2);
    // end if;
    return qoint, r;
end intrinsic;

intrinsic DivisorPower(point::ECPoint, n::RngIntElt) -> ECPoint
    {}
    EC := point`Parent;
    X := EC`X;
    CalculateBasisP0inf(~point);
    if n eq 0 then
        return UnitDivisorBasisRep(EC);
    end if;
    if n lt 0 then
        n := -n;
        Dpow := InvertBasisRep(point);
    else
        Dpow := point;
    end if;
    binary := IntegerToSequence(n, 2);
    qoint := UnitDivisorBasisRep(EC);
    for i in [0..#binary-1] do
        if binary[i+1] eq 1 then
            qoint := AddDivisorsIdealRepresentation(qoint, Dpow);
        end if;
        if i+1 ne #binary then
            Dpow := AddDivisorsIdealRepresentation(Dpow, Dpow);
        end if;
    end for;
    return qoint;
end intrinsic;

intrinsic DivisorReductionWithDinf(point::ECPoint, n::RngIntElt) -> ECPoint
    {}
    qoint, r := DivisorReduction(point, n);
    // I want to multiply Pinf with x^r;
    EC := qoint`Parent;
    kt := PolynomialRing(EC`k);
    r := -r;
    if r gt 0 then
        qoint`BasisPinf[2] *:= EC`RRinf.2^r; // Multiplyinf the denominator with x^-r
        qoint`BasisPinfinv[1] *:= kt.1^r;
    else
        qoint`BasisPinf[1] *:= kt.1^-r;
        qoint`BasisPinfinv[2] *:= EC`RRinf.2^-r;
    end if;
    return qoint;
end intrinsic;

intrinsic LinearCombinationBasisRep(points::List, pow::[RngIntElt]) -> ECPoint
    {}
    assert #points eq #pow;
    EC := points[1]`Parent;
    kt := PolynomialRing(EC`k);
    points_pow := [**];
    r := 0;
    for i in [1..#points] do
		if pow[i] ne 0 then
			point, rr := DivisorReduction(points[i], pow[i]);
			Append(~points_pow, point);
			r +:= rr;
		end if;
    end for;
    point := UnitDivisorBasisRep(points[1]`Parent);
    for i in [1..#points_pow] do
        point := AddDivisorsIdealRepresentation(point, points_pow[i]);
        point, rr := ElementaryReduction(point);
        r +:= rr;
    end for;
    r := -r;
    if r gt 0 then
        point`BasisPinf[2] *:= EC`RRinf.2^r; // Multiplyinf the denominator with x^-r
        point`BasisPinfinv[1] *:= kt.1^r;
    else
        point`BasisPinf[1] *:= kt.1^-r;
        point`BasisPinfinv[2] *:= EC`RRinf.2^-r;
    end if;
    return point;
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                    Into CatDiv                                 //
//                                                                //
////////////////////////////////////////////////////////////////////

/*
Given:
    - a, b elements with b | a
    - n the Length of the basis representation
    - kt the polynomial ring
Return
    - c with a = b*c
Via Linear Algebra and Basis Representations
*/
intrinsic DivideElementOut(a,b,n,kt : allow_inv := false) -> .
    {}
    M := RepMat(kt, b, n, Parent(b));
    if allow_inv then
        S, r := SolveOverKxxinv(M, Matrix([ StandardBasisRepresentation(a, n : kt := kt) ]));
        c := BasisRepToElt(Eltseq(S), Parent(b));
        assert3 a*Parent(a).2^r eq b * c;
        return c, r;
    else
        S := Solution(M, Matrix([ StandardBasisRepresentation(a, n : kt := kt) ]));
        c := BasisRepToElt(Eltseq(S), Parent(b));
        assert3 a eq b * c;
        return c;
    end if;
end intrinsic;

// function?
/*
Given:
    - I1, I2 fractional ideals in Basis Rep, with I1*I2 = 1
    - A the ambient ring
Return
    - ai in I1, bi in I2, such that sum ai*bi = 1
*/
intrinsic CalculateRepOf1(I1::List, I2::List, A::Rng) -> SeqEnum, SeqEnum
    {}
    J1 := I1[1];
    J2 := I2[1];

    kt := Parent(J1[1,1]);
    n := Nrows(J1);

    B := [];
    for r in Rows(J2) do
        a := BasisRepToElt(Eltseq(r), A);
        M := RepMat(kt, a, n, A);
        Append(~B, J1*M);
    end for;
    JJ := VerticalJoin(B);

    d := I1[2]*I2[2];
    dd := Matrix([[ Evaluate(f, [0, kt.1]) : f in StandardBasisRepresentation(d, n)]])[1];

    assert2 dd in RowSpace(JJ);
    lambda := Solution(JJ, dd);
    assert3 dd eq lambda * JJ;
    // Todo: Reduce lambda...
    K := KernelMatrix(JJ);
    if IsFinite(BaseRing(kt)) then
        lambda := ReduceMod(lambda, K);    
    end if;
    assert3 dd eq lambda * JJ;
    lambda := Eltseq(lambda);

    ai_no_den := [ BasisRepToElt(Eltseq(r), A) : r in Rows(J1) ];
    bi_no_den := [ BasisRepToElt(Eltseq(&+[ lambda[i + n*(j - 1)]*J2[j] : j in [1..n]]), A) : i in [1..n] ];
    // assert3 &+[ai_no_den[i]*bi_no_den[i] : i in [1..n]] eq d;
    ci_no_den := [ ai_no_den[i] * bi_no_den[i] : i in [1..n] ];
    assert3 &+ ci_no_den eq d;
    // Divide d out:
    ci := [ DivideElementOut(c, d, n, kt) : c in ci_no_den ];

    return [* ai_no_den, I1[2] *], [* bi_no_den, I2[2] *], ci;
end intrinsic;

// make this a function
intrinsic divide_out_nominator(num, d, pos, X, kt, A) -> .
    {}
    if pos gt 0 then
        // Shift int0 A0, and divide out using Basis representation
        numA, n := ShiftPolyIntoA0(num, X);
        nnumA, r := DivideElementOut(numA, d[2], 2*X`Power, kt : allow_inv := true);
        nnum := ShiftPolyFromA0(nnumA, X) / BaseRing(A).1^(n + r);
    else
        numA, n := ShiftPolyIntoAinf(num, X);
        nnumA, r := DivideElementOut(numA, d[1], 2*X`Power, kt : allow_inv := true);
        nnum := ShiftPolyFromAinf(nnumA, X) * BaseRing(A).1^(n + r);
    end if;
    return nnum;
end intrinsic;

intrinsic P0infToCohomBasisRep(~point)
    {}
    EC := point`Parent;
    kt := PolynomialRing(EC`k);
    X := EC`X;
    A := X`A0inf;
    a0iA, b0iA, c0iA := CalculateRepOf1(point`BasisP0, point`BasisP0inv, EC`R0);
    ainfiA, binfiA, cinfiA := CalculateRepOf1(point`BasisPinf, point`BasisPinfinv, EC`RRinf);

    a0i := ShiftPolyFromA0(a0iA[1], X);
    d0 := a0iA[2];
    b0i := ShiftPolyFromA0(b0iA[1], X);
    assert3 ShiftPolyFromA0(b0iA[2], X) eq A!1;
    c0i := ShiftPolyFromA0(c0iA, X);

    ainfi := ShiftPolyFromAinf(ainfiA[1], X);
    dinf := ainfiA[2];
    binfi := ShiftPolyFromAinf(binfiA[1], X);
    // assert3 ShiftPolyFromAinf(binfiA[2], X) eq A!1; 
    // This can be a power of x...
    if ShiftPolyFromAinf(binfiA[2], X) ne A!1 then
        binfi := [ b*BaseRing(A).1^Degree(binfiA[2]) : b in binfi];
    end if;
    cinfi := ShiftPolyFromAinf(cinfiA, X);

    d := [* dinf, d0 *];

    U := [* cinfi, c0i *];
    C := New(CechChain); C`Cover := U; C`Curve := EC`X; C`Power := 1; C`Type := "mult"; C`Localisation := false;
    elm := AssociativeArray();

    ai := [* ainfi, a0i *];
    bi := [* binfi, b0i *];
    ci := [* cinfi, c0i *];


    for key in KeysOfCover(U, 2) do
        // "\n"^30;
        // key := Random(KeysOfCover(U,2));
        // key;
        num := GetDenominator(ai, key[2])*GetDenominator(bi, key[1]);
        invnum := GetDenominator(ai, key[1])*GetDenominator(bi, key[2]);
        denom := [ GetDenominator(ci, key[1]), GetDenominator(ci, key[2]) ];
        // Now we have to divide d0 / dinf from num;
        num := divide_out_nominator(num, d, key[2], X, kt, A);
        invnum := divide_out_nominator(invnum, d, key[1], X, kt, A);

        elm[key] := FractionSetDenum(A, num, denom, [0, 1], invnum, [1, 0] ); // [0,1] in right order?
        // elm[key] := GetDenominator(xxi, key[2])*GetDenominator(xxi, key[1])^-1;
        // ReducePowers(elm[key], key, X);
        // RemoveSuperfluousDenominators(~elm[key]);
    end for;

    a := CreateCChainElt(C, elm : check_numerators := true);
    point`CohomElt := a;

    // x0i := [* FractionSetDenum(A, a0i[1][i], [c0i[i], a0i[2]], [1, 1], b0i[1][i], [0, 0]) : i in [1..#a0i[1]] *];
    // xinfi := [* FractionSetDenum(A, ainfi[1][i], [cinfi[i], ainfi[2]], [1, 1], binfi[1][i], [0, 0]) : i in [1..#ainfi[1]] *];
    // Elm := [* xinfi, x0i *];
    // D := CreateCartierDivisor(U, Elm);

    // point`CatDiv := D;
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                         Reduce Point                           //
//                                                                //
////////////////////////////////////////////////////////////////////

/*
Given:
    - a
Calculate
    - b, such that a = b in H1 (not C)
    - b is 'easier' (in general a smaller cover, and smaller powers)
*/
intrinsic ReduceH1(a::CChainElt) -> CChainElt
    {}
    return ReduceH1(a, 1);
end intrinsic;

intrinsic ReduceH1(a::CChainElt, r::RngIntElt) -> CChainElt
    {}
    point := CohomologyToDivisor(a);
    CatDivToP0inf(~point);
    qoint := DivisorReductionWithDinf(point, r);
    P0infToCohomBasisRep(~qoint);
    return qoint`CohomElt;
end intrinsic;

intrinsic LinearCombinationBasisRepH1(aa::List, pow::[RngIntElt]) -> CChainElt
    {}
    X := aa[1]`Parent`Curve;
    EC := CreateECD(X : no_EC := true);
    points := [* CohomologyToDivisor(a, EC) : a in aa *];
    for i in [1..#points] do
        CatDivToP0inf(~points[i]);
    end for;
    if IsFinite(EC`k) then
        qoint := LinearCombinationBasisRep(points, pow);
    else
        qoint := UnitDivisorBasisRep(points[1]`Parent);
        for i in [1..#points] do
            qoint := AddDivisorsIdealRepresentation(qoint,DivisorPower(points[i], pow[i]));
        end for;
    end if;
    P0infToCohomBasisRep(~qoint);
    return qoint`CohomElt;
end intrinsic;

intrinsic CoverReduction(a::CChainElt) -> CChainElt
    {}
    X := a`Parent`Curve;
    EC := CreateECD(X : no_EC := true);
    point := CohomologyToDivisor(a, EC);
    CatDivToP0inf(~point);
    point`CatDiv;
    point`P0;
    point`Pinf;
    "start basis calc";
    CalculateBasisP0inf(~point);
    P0infToCohomBasisRep(~point);
    return point`CohomElt;
end intrinsic;

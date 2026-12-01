////////////////////////////////////////////////////////////////////
//                                                                //
//              Coordinates in the Mordell Weil Group             //
//                                                                //
////////////////////////////////////////////////////////////////////

/*
Returns the representation of p in the generators of the Mordell Weil group
So far we assume no torsion
Test:

// Torsion-Free
E := EllipticCurve([-28*4,25*4^2]);
// E := EllipticCurve([-1267,17230]); // alternate curve
// Torsion:
E := EllipticCurve([-5793471,2311690050]); // Z/2Z x Z/4Z x Z

G, g := MordellWeilGroup(E);
n := NumberOfGenerators(G);
gens := [ G.i : i in [1..n]];
gens_in_E := [ g(gen) : gen in gens ];
lambda := [ Random([-7..7]) : _ in [1..n] ];
p := seq_to_elt(lambda, gens_in_E);
lambda eq CoordinatesMordellWeil(p);
// For torsion this does not have to be true, since the coordinates are not unique
n := NumberOfGenerators(TorsionSubgroup(G));
ord := [ Order(G.i) : i in [1..NumberOfGenerators(TorsionSubgroup(G))] ];
lambda_mod := [ i le n select lambda[i] mod ord[i] else lambda[i] : i in [1..#lambda] ];
lambda_mod eq CoordinatesMordellWeil(p);
*/
intrinsic CoordinatesMordellWeil(p::PtEll, EC::EllipticCurveWithData) -> SeqEnum[RngIntElt]
    {}
    E := Curve(p);
    // G, g := MordellWeilGroup(E);
    G := EC`G;
    // n := NumberOfGenerators(G);
    // gens := [ G.i : i in [1..n]];
    // gens_in_E := [ g(gen) : gen in gens ];
    gens_in_E := EC`GeneratorsInE;
    n := EC`n;

    m := NumberOfGenerators(TorsionSubgroup(G));
    torsion_gens := [ gens_in_E[i] : i in [1..m] ];
    torsion_free_gens := [ gens_in_E[i] : i in [m+1..n] ]; // I think magma always puts the torsion in the front...

    lin_ind, coord_dependent := IsLinearlyIndependent(Append(torsion_free_gens, p));
    assert2 not lin_ind;
    // assert coord_dependent[n + 1] in [-1,1]; // for some reason, this is not always the case
    coord_p := coord_dependent[n-m+1];
    assert2 &and[IsDivisibleBy( coord_dependent[i], coord_p ) : i in [1..n-m] ];
    coord_torsion_free := [Integers()!(-coord_dependent[i] / coord_p) : i in [1..n-m] ];

    coord_torsion := [];
    if m ge 1 then
        p_torsion := m eq n select p else p - seq_to_elt(coord_torsion_free, torsion_free_gens);
        orders := [ Order(G.i) : i in [1..m] ];
        exps := [ [v[i] : i in [1..#orders]] : v in CartesianProduct([ [0..orders[i]-1] : i in [1..#orders] ]) ];
        for exp in exps do
            if seq_to_elt(exp, torsion_gens) eq p_torsion then
                coord_torsion := exp;
                break;
            end if;
        end for;
        assert3 seq_to_elt(coord_torsion, torsion_gens) eq p_torsion;
    end if;
    coord := coord_torsion cat coord_torsion_free;

    assert p eq seq_to_elt(gens_in_E, coord);
    return coord;
end intrinsic;

intrinsic CoordinatesMordellWeil(D::DivFunElt, EC::EllipticCurveWithData) -> SeqEnum[RngIntElt]
    {}
    assert IsFinite(EC`k);
    return Eltseq(D @@ EC`g);
end intrinsic;


////////////////////////////////////////////////////////////////////
//                                                                //
//                      Cartier Divisors                          //
//                                                                //
////////////////////////////////////////////////////////////////////

declare type CartierDivisor;

declare attributes CartierDivisor:
    Cover,
    Element;

declare type EllipticCurveWithData[ECPoint];

intrinsic Copy(D::CartierDivisor) -> CartierDivisor
    {}
    DD := New(CartierDivisor);
    DD`Cover := D`Cover;
    DD`Element := [* [* Copy(d) : d in D`Element[1] *], [* Copy(d) : d in D`Element[2] *] *];
    return DD;
end intrinsic;

intrinsic 'eq' (D::CartierDivisor, E::CartierDivisor) -> BoolElt
    {}
    is_eq := true; // This is not elegant. I am not sure why 'eq' does not work as intended...
    DE := D`Element; EE := E`Element;
    is_eq and:= #DE eq #EE;
    for i in [1..#DE] do
        is_eq and:= #DE[i] eq #EE[i];
        for j in [1..#DE[i]] do
            is_eq and:= DE[i][j] eq EE[i][j];
        end for;
    end for;
    return D`Cover eq E`Cover and is_eq;
    // return D`Cover eq E`Cover and D`Element eq E`Element;
end intrinsic;

intrinsic EqualInRefinement(D::CartierDivisor, E::CartierDivisor, X::CurveOverP1) -> BoolElt
    {}
    DD, EE := PassingToCommonRefinement(D, E, X);
    return DD eq EE;
end intrinsic;

intrinsic '*' (D::CartierDivisor, E::CartierDivisor) -> CartierDivisor
    {}
    assert D`Cover eq E`Cover; // TODO: Relax this with refinements...
    FE := [* [* *], [* *] *];
    DE := D`Element; EE := E`Element;
    for i in [1..#DE] do
        for j in [1..#DE[i]] do
           FE[i][j] := DE[i][j]*EE[i][j];
        end for;
    end for;
    F := CreateCartierDivisor(D`Cover, FE);
    return F;
end intrinsic;

intrinsic Inverse(D::CartierDivisor) -> CartierDivisor
    {}
    Einv1 := [* a^-1 : a in D`Element[1] *];
    Einv2 := [* a^-1 : a in D`Element[2] *];
    return CreateCartierDivisor(D`Cover, [* Einv1, Einv2 *]);
end intrinsic;

intrinsic UnitCartierDivisor(U::List) -> CartierDivisor
    {}
    unit := UnitFraction("mult", Parent(U[1][1]));
    D1 := [* unit : _ in U[1] *];
    D2 := [* unit : _ in U[2] *];
    return CreateCartierDivisor(U, [* D1, D2 *]);
end intrinsic;

intrinsic UnitCartierDivisor(D::CartierDivisor) -> CartierDivisor
    {}
    return UnitCartierDivisor(D`Cover);
end intrinsic;

intrinsic '^' (D::CartierDivisor, n::RngIntElt) -> CartierDivisor
    {}
    if n eq 0 then
        return UnitCartierDivisor(D`Cover);
    elif n gt 0 then
        return D*D^(n-1);
    else
        return Inverse(D)*D^(n+1);
    end if;
end intrinsic;


function refine_cart_div_element(D, V, sigma, i)
    U := D`Cover;
    sig := GetDenominator(sigma, i);
    iU := sig[1];
    a := Copy(GetDenominator(D`Element, iU));
    pos := Position(a`Denominators, GetDenominator(U, iU));
    if pos ne 0 then
        a`Denominators[pos] := GetDenominator(V, i);
        a`Numerator *:= sig[2]^a`Powers[pos];
    else
        error "I will fix this later...";
    end if;
    return a;
end function;

/*
Test:
k := Rationals();
a := -5793471; b := 2311690050;
EC := CreateECD(k, k!a, k!b);
X := EC`X;
E := EllipticCurve([a,b]);
G, g := MordellWeilGroup(E);
p1 := g(G.1);
p2 := g(G.2);

point1 := CreateECPoint(p1, EC);
point2 := CreateECPoint(p2, EC);

PointToP0inf(~point1);
P0infToCatDiv(~point1);
CatDivToCohomology(~point1);
a1 := point1`CohomElt;
D1 := point1`CatDiv;

PointToP0inf(~point2);
P0infToCatDiv(~point2);
CatDivToCohomology(~point2);
a2 := point2`CohomElt;
D2 := point2`CatDiv;

U12, sig1, sig2 := CommonRefinement(X, D1`Cover, D2`Cover);
E1 := PassingToRefinement(D1, U12, sig1);
E2 := PassingToRefinement(D2, U12, sig2);
E12 := E1*E2^3;
point12 := CreateECPoint(E12, EC);
CatDivToCohomology(~point12);
a12 := point12`CohomElt;

aa1 := PassingToRefinement( a1, U12, sig1 );
aa2 := PassingToRefinement( a2, U12, sig2 );

a12 eq aa1*aa2*aa2*aa2;
*/
intrinsic PassingToRefinement(D::CartierDivisor, V::List, sigma::List) -> CartierDivisor
    {}
    E1 := [* refine_cart_div_element(D, V, sigma, -i) : i in [1..#V[1]] *];
    E2 := [* refine_cart_div_element(D, V, sigma, i) : i in [1..#V[2]] *];
    E := [* E1, E2 *];
    D := CreateCartierDivisor(V, E);
    return D;
end intrinsic;

intrinsic PassingToCommonRefinement(D1::CartierDivisor, D2::CartierDivisor, X::CurveOverP1) -> CartierDivisor, CartierDivisor
    {}
    if D1`Cover eq D2`Cover then
        return D1,D2;
    end if;

    U12, sig1, sig2 := CommonRefinement(X, D1`Cover, D2`Cover);
    E1 := PassingToRefinement(D1, U12, sig1);
    E2 := PassingToRefinement(D2, U12, sig2);
    return E1, E2;
end intrinsic;

intrinsic LatexCartierDivisor(D::CartierDivisor : NameCurve:= "X", Caption:="\\textcolor{blue}{to add}") -> MonStgElt
    {}
    // ret := "$\\SU = (D_{"*NameCurve*"_0}(f))_{f \\in L_1} \\cup (D_{"*NameCurve*"_\\inf}(g))_{g \\in L_2}$";
    // ret *:= " for $L_1 = (";
    // ret *:= Join([ReplaceChar(Sprint(u), "x", "s") : u in D`Cover[2] ], " , ");
    // ret *:= ")$ and $L_2 = (";
    // ret *:= Join([ReplaceChar(Sprint(u), "x", "s") : u in D`Cover[1] ], " , ");
    // ret *:= ")$";
    // ret := "The cover is given by $E_0 = (";
    // ret *:= Join([ReplaceChar(Sprint(u), "x", "s") : u in D`Cover[2] ], " , ");
    // ret *:= ")$ and $E_\\inf = (";
    // ret *:= Join([ReplaceChar(Sprint(u), "x", "s") : u in D`Cover[1] ], " , ");
    // ret *:= ")$";
    ret := "";

    tab := "\n\\begin{table}[H]
\\begin{center}
\\caption{"*Caption*"}
\\begin{tabular}{c|c|c|c}
$U_i$ & $e$ & $x_i$ Numerator & $x_i$ Denominator\\\\ 
\\hline
";
    for i in [1..#D`Cover[2]] do
        e := D`Cover[2][i];
        a := D`Element[2][i];
        tab *:= "$D_{S_0}(e)$ & $"*PolyToLatex(e)
            *"$ & $"*PolyToLatex(a`Numerator)
            *"$ & $e^{"*Sprint(a`Powers[1])*"}$\\\\ \n";
    end for;
    for i in [1..#D`Cover[1]] do
        e := D`Cover[1][i];
        a := D`Element[1][i];
        tab *:= "$D_{S_\\inf}(e)$ & $"*ReplaceChar(Sprint(e), "x", "s")
            *"$ & $"*PolyToLatex(a`Numerator)
            *"$ & $e^{"*Sprint(a`Powers[1])*"}$\\\\ \n";
    end for;


    tab *:= "\\end{tabular}
\\end{center}
\\end{table}";
    ret *:= tab;
    ret := ReplaceChar(ret, "*", "");
    return ret;
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                      Creations                                 //
//                                                                //
////////////////////////////////////////////////////////////////////

declare attributes EllipticCurveWithData:
    k, a, b,
    E,
    G, g,
    n,
    GeneratorsMW, GeneratorsInE,
    Generators,
    GeneratorNotRefined,
    kx, Pol,
    F, R0, Rinf,
    Finv, RRinf,
    X,
    DInf;

declare attributes ECPoint:
    Parent,
    p, // Point of E
    WeilDiv,
    Degree,
    P0, Pinf, // ideals of R0 / Rinf
    a0i, b0i, c0i, ainfi, binfi, cinfi,
    BasisP0, BasisPinf,
    BasisP0inv, BasisPinfinv,
    Mtrafo,
    CatDiv,
    CatDivA0Ainf,
    CohomElt;

intrinsic CreateCartierDivisor(U::List, Element::List) -> CartierDivisor
    {}
    D := New(CartierDivisor);
    D`Cover := U;
    D`Element := Element;
    return D;
end intrinsic;

intrinsic CreateCartierDivisor(U::SeqEnum, Element::List) -> CartierDivisor
    {}
    D := New(CartierDivisor);
    D`Cover := U;
    D`Element := Element;
    return D;
end intrinsic;

intrinsic CreateECDFiniteField(k::FldFin, a::FldFinElt, b::FldFinElt : no_EC := false) -> EllipticCurveWithData
    {}
    ED := New(EllipticCurveWithData);
    ED`k := k;
    ED`a := a;
    ED`b := b;
    ED`E := EllipticCurve([a,b]);

    kx<x> := PolynomialRing(k);
    ED`kx := kx;
    Pol<y> := PolynomialRing(ED`kx);
    ED`Pol := Pol;
    // F<yy> := FunctionField(y^2 - x^3 - a*x - b);

    F := FunctionField(ED`E);

    F := AlgorithmicFunctionField(F);

    ED`F := F;
    ED`R0 := MaximalOrderFinite(F);
    ED`Rinf := MaximalOrderInfinite(F); // Is this what I want??? Cureful, this is too much...

    if not no_EC then
        ED`G, ED`g := ClassGroup(F);
        ED`n := NumberOfGenerators(ED`G);
        ED`GeneratorsMW := [ ED`G.i : i in [1..ED`n]];
        ED`GeneratorsInE := [ ED`g(gen) : gen in ED`GeneratorsMW ];
    end if;

    Finv<yyinv> := FunctionField(y^2 - x - a*x^3 - b*x^4);
    ED`Finv := Finv;
    ED`RRinf := MaximalOrderFinite(Finv);

    ED`X := CreateEllipticCurveOverP1(k, a, b);
    AddInfiniteWeilDivisor(~ED);

    return ED;
end intrinsic;

intrinsic CreateECD(k::Fld, a::FldElt, b::FldElt : no_EC := false) -> EllipticCurveWithData
    {}
    if IsFinite(k) then
        return CreateECDFiniteField(k,a,b : no_EC := no_EC);
    end if;

    ED := New(EllipticCurveWithData);
    ED`k := k;
    ED`a := a;
    ED`b := b;

    if not no_EC then
        ED`E := EllipticCurve([a,b]);
        ED`G, ED`g := MordellWeilGroup(ED`E);
        ED`n := NumberOfGenerators(ED`G);
        ED`GeneratorsMW := [ ED`G.i : i in [1..ED`n]];
        ED`GeneratorsInE := [ ED`g(gen) : gen in ED`GeneratorsMW ];
    end if;

    kx<x> := PolynomialRing(k);
    ED`kx := kx;
    Pol<y> := PolynomialRing(ED`kx);
    ED`Pol := Pol;
    F<yy> := FunctionField(y^2 - x^3 - a*x - b);
    ED`F := F;
    ED`R0 := MaximalOrderFinite(F);
    ED`Rinf := MaximalOrderInfinite(F); // Is this what I want??? Cureful, this is too much...

    Finv<yyinv> := FunctionField(y^2 - x - a*x^3 - b*x^4);
    ED`Finv := Finv;
    ED`RRinf := MaximalOrderFinite(Finv);

    ED`X := CreateEllipticCurveOverP1(k, a, b);
    AddInfiniteWeilDivisor(~ED);

    return ED;
end intrinsic;

intrinsic CreateECD(k::Fld, a::RngIntElt, b::RngIntElt : no_EC := false) -> EllipticCurveWithData
    {}
    return CreateECD(k, k!a, k!b : no_EC := no_EC);
end intrinsic;

intrinsic CreateECD(E::CrvEll) -> EllipticCurveWithData
    {}
    coeff := Coefficients(E);
    assert2 &and[coeff[i] eq 0 : i in [1..3]];
    a := coeff[4]; b := coeff[5];
    EC := CreateECD(BaseField(E), a, b : no_EC := true);
    EC`E := E;
    return EC;
end intrinsic;

intrinsic CreateECD(X::CurveOverP1 : no_EC := false) -> EllipticCurveWithData
    {}
    if X`Power eq 1 then
        EC := CreateECD(X`BaseField, X`a, X`b : no_EC := no_EC);
        EC`X := X;
        return EC;
    end if;

    EC := New(EllipticCurveWithData);
    EC`k := X`BaseField;
    EC`a := X`a;
    EC`b := X`b;
    EC`kx := BaseRing(X`P0inf);
    EC`R0 := X`A0;
    EC`RRinf := X`Ainf;

    EC`X := X;
    return EC;
end intrinsic;

intrinsic CreateECPoint(p::PtEll) -> ECPoint
    {}
    point := New(ECPoint);
    point`Parent := CreateECD(Curve(p));
    point`p := p;

    return point;
end intrinsic;

intrinsic CreateECPoint(p::PtEll, EC::EllipticCurveWithData) -> ECPoint
    {}
    point := New(ECPoint);
    point`Parent := EC;
    point`p := p;

    return point;
end intrinsic;

intrinsic CreateECPoint(D::DivFunElt, EC::EllipticCurveWithData) -> ECPoint
    {}
    point := New(ECPoint);
    point`Parent := EC;
    point`WeilDiv := D;
    return point;
end intrinsic;

intrinsic CreateECPoint(D::CartierDivisor, X::CurveOverP1) -> ECPoint
    {}
    point := New(ECPoint);
    point`Parent := CreateECD(X`BaseField, X`a, X`b);
    point`Parent`X := X;
    point`CatDiv := D;

    return point;
end intrinsic;

intrinsic CreateECPoint(D::CartierDivisor, EC::EllipticCurveWithData) -> ECPoint
    {}
    point := New(ECPoint);
    point`Parent := EC;
    point`CatDiv := D;

    return point;
end intrinsic;

intrinsic Copy(point::ECPoint) -> ECPoint
    {}
    qoint := New(ECPoint);
    atts := ["Parent", "p", "WeilDiv", "Degree", "P0", "Pinf", "a0i", "b0i", "c0i", "ainfi", "binfi", "cinfi", "BasisP0",
            "BasisP0inv", "BasisPinf", "BasisPinfinv" ];
    atts_copy := ["CatDiv", "CatDivA0Ainf", "CohomElt"];

    for att in atts do
        if HasAttribute(point, att) then
            qoint``att := point``att;
        end if;
    end for;
    for att in atts_copy do
        if HasAttribute(point, att) then
            qoint``att := Copy(point``att);
        end if;
    end for;
    return qoint;
end intrinsic;


intrinsic FToA0inf(EC::EllipticCurveWithData, a::FldFunElt) -> RngUPolResElt
    {}
    return EC`X`A0inf!PolynomialRepresentative(a);
end intrinsic;

intrinsic A0infToF(EC::EllipticCurveWithData, a::RngUPolResElt) -> FldFunElt
    {}
    return EC`F!EC`X`P0inf!a;
end intrinsic;


////////////////////////////////////////////////////////////////////
//                                                                //
//                      Printing                                  //
//                                                                //
////////////////////////////////////////////////////////////////////

intrinsic Print(D::CartierDivisor)
    {}
    printf "Cover :" cat StringCover(D`Cover);
    printf "\nElement :" cat StringCover(D`Element);
end intrinsic;

intrinsic Print(EC::EllipticCurveWithData)
    {}
    printf "The Elliptic curve given by: ";
    Print(EC`X);
end intrinsic;

function print_if_calculated(point, name)
    if HasAttribute(point, name) then
        return Sprint(point``name);
    else
        return "Not Calculated";
    end if;
end function;

intrinsic Print(point::ECPoint)
    {}
    // for name in ["p", "WeilDiv", "P0", "Pinf", "CatDiv", "CatDivA0Ainf", "CohomElt"] do
    for name in ["p", "WeilDiv", "P0", "Pinf", "CatDiv", "CohomElt"] do
        printf "\n" cat "-"^70 cat "\n" cat name cat ": " cat print_if_calculated(point, name);
    end for;
end intrinsic;

intrinsic LatexIdeal(D::ECPoint) -> MonStgElt
    {}
    
    P0 := D`P0;
    Pinf := D`Pinf;
    gen_0 := Join([PolyToLatex(g) : g in Generators(P0)], ", ");
    gen_inf := Join([PolyToLatex(g) : g in Generators(Pinf)], ", ");
    ret := "(\\langle "*gen_0*" \\rangle_{A_0}, ";
    ret *:= "\\langle "*gen_inf*" \\rangle_{A_\\inf})";
    ret := ReplaceBlock(ret, "$.1", "y");
    return ret;
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//              Switching between the representations             //
//                                                                //
////////////////////////////////////////////////////////////////////

////////////////////////////////////////////////////////////////////
//                                                                //
//                      Point <-> Weil Divisor                    //
//                                                                //
////////////////////////////////////////////////////////////////////

/*
Test:
a := -5793471; b := 2311690050;
E := EllipticCurve([a,b]);
G, g := MordellWeilGroup(E);
p := g(G.1);

P<x> := PolynomialRing(Rationals());
Pol<y> := PolynomialRing(P);
F<yy> := FunctionField(y^2 - x^3 - a*x - b);
R0 := MaximalOrderFinite(F);
P0 := R0*(x - p[1]) + R0*(yy - p[2]); // ???

p eq IdealIntoPoint(P0, E);
*/
intrinsic IdealIntoPoint(P0::RngFunOrdIdl, E::CrvEll) -> PtEll
    {}
    pb0 := Place(P0);
    F := FunctionField(Order(P0));
    return E![Evaluate(F!BaseRing(F).1, pb0), Evaluate(F.1, pb0)];
end intrinsic;

intrinsic PointToWeilDivisor(~point::ECPoint)
    {}
    require HasAttribute(point, "p") : "There has to be a point";
    p := point`p;
    EC := point`Parent;
    E := EC`E;
    if p eq E![0,1,0] then
        D := EC`DInf;
        // Pinf := ideal< EC`Rinf | [ 1 / (BaseRing(EC`R0).1), EC`Rinf.2] >;
        // point`WeilDiv := Divisor(1*EC`R0, Pinf);
    else
        // P0 := EC`R0*(EC`kx.1 - p[1]) + EC`R0*(EC`F.1 - p[2]);
        P0 := ideal< EC`R0 | [EC`kx.1 - p[1], EC`F.1 - p[2]] >;
        if IsFinite(EC`k) then
            D := Divisor(P0, 1*EC`Rinf);
        else
            D := Divisor(P0, 1*EC`Rinf) - EC`DInf;
        assert2 Degree(D) eq 0;
        end if;
    end if;
    // assert2 #Basis(D) eq 1; // Not if a subtractt DInf
    if HasAttribute(point, "WeilDiv") then
        assert D eq point`WeilDiv;
        printf "Checked\n";
    else
        point`WeilDiv := D;
    end if;
end intrinsic;

intrinsic PointToWeilDivisor(p::PtEll) -> DivFunElt
    {}
    point := CreateECPoint(p);
    PointToWeilDivisor(~point);
    return point`WeilDiv;
end intrinsic;

intrinsic WeilDivToPoint(~point::ECPoint)
    {}
    EC := point`Parent;
    assert HasAttribute(point, "WeilDiv");
    DD := point`WeilDiv;

    if  DD eq EC`DInf then
        p := EC`E![0,1,0];
    else
        R0 := EC`R0;
        Rinf := EC`Rinf;

        xx0 := R0!BaseRing(R0).1;
        yy0 := R0!R0.2;
        xxinf := Rinf!(1 / xx0);
        yyinf := Rinf!Rinf.2;

        // assert Degree(DD) eq 0;
        point`Degree := Degree(DD);
        DD -:= (Degree(DD) - 1)*EC`DInf;
        assert #Basis(DD) eq 1;
        PDiv := Divisor(Representative(Basis(DD))) + DD;
        PP := Representative(Support(PDiv));
        // PP := Support(DD)[1];
        if PDiv eq EC`DInf then
            p := EC`E![0,1,0];
        else
            p := EC`E![Evaluate(xx0, PP), Evaluate(yy0, PP)];
        end if;

    end if;
    if HasAttribute(point, "p") then
        assert p eq point`p;
        printf "Checked\n";
    else
        point`p := p;
    end if;
end intrinsic;

intrinsic AddInfiniteWeilDivisor(~EC)
    {}
    Pinf := ideal< EC`Rinf | [ 1 / (BaseRing(EC`R0).1), EC`Rinf.2] >;
    EC`DInf := Divisor(1*EC`R0, Pinf); 
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                          WeilDiv -> P0, Pinf                   //
//                                                                //
////////////////////////////////////////////////////////////////////

/*
pp := 17;
k := GF(pp);
SetSeed(3347);
a := Random(k); b := Random(k);
EC := CreateECDFiniteField(k,a,b);
G := EC`G;
g := EC`g;
point := CreateECPoint(g(Random(G)), EC);
WeilDivToP0inf(~point);
P0infToCatDiv(~point);
CatDivToCohomology(~point);
*/
intrinsic WeilDivToP0inf(~point)
    {}
    EC := point`Parent;
    assert IsFinite(EC`k); // I think?? I only want to do this for finite fields???
    D := point`WeilDiv;
    I0, IIinf := Ideals(D);

    denom := Denominator(I0);
    I0s := I0*denom / Parent(denom).1^Degree(denom);
    denominv := InvertLaurentPolynomial(denom / Parent(denom).1^Degree(denom));

    B0 := BasisMatrix(I0s);
    M := Matrix(RationalFunctionField(EC`k), 2, 2, [1,0,0,BaseRing(EC`R0).1^2]);
    B0inf :=  B0*M;

    Binf := IntersectionLaurentModulePolynomialRing(B0inf : inv := true);

    omega := [EC`RRinf.1, EC`RRinf.2];

    Binf1 := BasisMatrix(IIinf);
    Iinf1 := ideal< EC`RRinf | FamilyMultiplication(omega, InvertLaurentPolynomial(Transpose(Binf1))) >;
    Iinf2 := ideal< EC`RRinf | FamilyMultiplication(omega, InvertLaurentPolynomial(Transpose(Binf))) >;

    Iinf := Iinf1 meet Iinf2;
    Iinf /:= denominv;

    // CCinf := BasisMatrix(IIinf);
    Cinf := BasisMatrix(Iinf);
    eta := [EC`Rinf.1, EC`Rinf.2];
    // assert2 IIinf eq ideal< EC`Rinf | FamilyMultiplication(eta, Transpose(CCinf)) >;
    // assert3 IIinf eq ideal< EC`Rinf | FamilyMultiplication(eta, InvertLaurentPolynomial(Transpose(Cinf))) >;

    if HasAttribute(point, "P0") then
        assert point`P0 eq I0;
        assert point`Pinf eq Iinf;
        printf "Checked\n";
    else
        point`P0 := I0;
        point`Pinf := Iinf;
    end if;
end intrinsic;


////////////////////////////////////////////////////////////////////
//                                                                //
//                          Point -> P0, Pinf                     //
//                                                                //
////////////////////////////////////////////////////////////////////

intrinsic PointToP0inf(~point::ECPoint)
    {}
    p := point`p;
    EC := point`Parent;
    if p eq EC`E![0,1,0] then
        P0 := 1*EC`R0;
        Pinf := EC`kx.1*EC`RRinf + EC`Finv.1*EC`RRinf;
    else
        yy := EC`F.1;
        yyx := EC`Finv.1;
        x := EC`kx.1;

        P0 := EC`R0*(x - p[1]) + EC`R0*(yy - p[2]);

        if p[1] eq 0 then
            Pinf := 1*EC`RRinf;
        else
            Pinf := (x - 1/p[1])*EC`RRinf + (yyx - p[2]/p[1]^2)*EC`RRinf;
        end if;
        if not IsFinite(EC`k) then
            Ppinf := EC`kx.1*EC`RRinf + EC`Finv.1*EC`RRinf;
            Pinf := Pinf*Ppinf^-1;
        end if;
    end if;
    if HasAttribute(point, "P0") then
        assert point`P0 eq P0 and point`Pinf eq Pinf;
        printf "Checked\n";
    else
        point`P0 := P0;
        point`Pinf := Pinf;
        Calculate_a0i(~point);
        Calculate_ainfi(~point);
    end if;
end intrinsic;

// intrinsic PointToP0inf(~point::ECPoint)
//     {}
//     p := point`p;
//     EC := point`Parent;
//     if p eq EC`E![0,1,0] then
//         P0 := 1*EC`R0;
//         Pinf := EC`kx.1*EC`RRinf + EC`Finv.1*EC`RRinf;
//     else
//         yy := EC`F.1;
//         yyx := EC`Finv.1;
//         x := EC`kx.1;

//         P0 := EC`R0*(x - p[1]) + EC`R0*(yy - p[2]);

//         if p[1] eq 0 then
//             Pinf := EC`RRinf;
//         else
//             Pinf := (x - 1/p[1])*EC`RRinf + (yyx - p[2]/p[1]^2)*EC`RRinf;
//         end if;
//     end if;
//     if HasAttribute(point, "P0") then
//         assert point`P0 eq P0 and point`Pinf eq Pinf;
//         printf "Checked\n";
//     else
//         point`P0 := P0;
//         point`Pinf := Pinf;
//         Calculate_a0i(~point);
//         Calculate_ainfi(~point);
//     end if;
// end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                    Calculating ai, bi, ci                      //
//                                                                //
////////////////////////////////////////////////////////////////////

/*
Given:
    - a point, as above
calculate:
    - ai a sequence over P0
    - bi a sequence over P0^-1
such that
    - 1 = sum_i ai[i]*bi[i]
Test:
k := Rationals();
a := -5793471; b := 2311690050;

EC := CreateECD(k, k!a, k!b);

E := EllipticCurve([a,b]);

G, g := MordellWeilGroup(E);
n := NumberOfGenerators(G);
gens := [ G.i : i in [1..n]];
gens_in_E := [ g(gen) : gen in gens ];

p := g(G.1); // Turn this into an element of C / H
point := CreateECPoint(p);

a0iEC(point);
*/
function help_ai(kx, P0)
    B0 := Basis(P0);
    B0inv := Basis(P0^-1);

    gens := [ u*v : u in B0, v in B0inv ];

    M := Matrix([ Eltseq(g) : g in gens]);
    MP := Matrix(kx, Nrows(M), Ncols(M), [ kx!e : e in Eltseq(M) ]);

    H, P := HermiteForm(MP); // H = P*MP
    assert2 H[1,1] eq 1;
    assert2 H[1,2] eq 0;

    coord := RowSequence(P)[1];
    assert seq_to_elt(coord, gens) eq 1;


    ai := B0;
    bi := [ seq_to_elt([coord[i + #B0inv*k] : k in [0..#B0inv-1]], B0inv)  : i in [1..#B0] ];
    assert2 seq_to_elt(ai,bi) eq 1;
    ci := [ai[i]*bi[i] : i in [1..#ai] ];
    return ai, bi, ci;
end function;

intrinsic Calculate_a0i(~point::ECPoint)
    {}
    if not HasAttribute(point, "a0i") then
        // F := FunctionField(Order(P0));
        // k := BaseField(BaseField(F));
        // a, b := Explode(Coefficients(PolynomialRing(k)!-Coefficient(DefiningPolynomial(F), 0))[2..1 by -1]); // ChatGPT
        P0 := point`P0;

        EC := point`Parent;
        if P0 eq 1*EC`R0 then
            point`a0i := [ EC`F!1 ];
            point`b0i := [ EC`F!1 ];
            point`c0i := [ EC`F!1 ];
            return;
        end if;

        ai, bi, ci := help_ai(point`Parent`kx, P0);

        point`a0i := ai;
        point`b0i := bi;
        point`c0i := ci;
        assert2 &+point`c0i eq 1;
    end if;
end intrinsic;

intrinsic a0iEC(point::ECPoint) -> SeqEnum
    {}
    Calculate_a0i(~point);
    return point`a0i;
end intrinsic;

intrinsic b0iEC(point::ECPoint) -> SeqEnum
    {}
    Calculate_a0i(~point);
    return point`b0i;
end intrinsic;

intrinsic c0iEC(point::ECPoint) -> SeqEnum
    {}
    Calculate_a0i(~point);
    return point`c0i;
end intrinsic;

function full_switch_in_EC(p)
    if p eq 0 then
        return 0;
    end if;
    // y -> y*x^2
    p1 := seq_to_elt( Coefficients(p), [ (Parent(p).1*BaseRing(Parent(p)).1^2)^i : i in [0..Degree(p)]] );
    // x -> x^-1;
    coeffs := Coefficients(p1);
    inv_coeffs := [ Evaluate( c, 1/BaseRing(Parent(p)).1 ) : c in coeffs ];
    p2 := seq_to_elt( inv_coeffs, [ Parent(p).1^i : i in [0..Degree(p)] ]);
    return p2;
end function;

function full_switch_in_EC_seq(seq)
    return [ full_switch_in_EC(s) : s in seq ];
end function;

/*
Test:
k := Rationals();
a := -5793471; b := 2311690050;

EC := CreateECD(k, k!a, k!b);

E := EllipticCurve([a,b]);

G, g := MordellWeilGroup(E);
n := NumberOfGenerators(G);
gens := [ G.i : i in [1..n]];
gens_in_E := [ g(gen) : gen in gens ];

p := g(G.1); // Turn this into an element of C / H
point := CreateECPoint(p);
a0iEC(point);
b0iEC(point);

Calculate_ainfi(~point);
point`ainfi;
point`binfi;
point`cinfi;
*/
intrinsic Calculate_ainfi(~point::ECPoint)
    {}
    EC := point`Parent;
    if point`Pinf eq 1*EC`RRinf then
        point`ainfi := [ EC`F!1 ];
        point`binfi := [ EC`F!1 ];
        point`cinfi := [ EC`F!1 ];
    else
        Finv := EC`Finv;
        // Pinf is given as an ideal of RRinf subset Finv.
        // I now want then in Rinf subset F.
        tai, tbi, _ := help_ai(EC`kx, point`Pinf);
        // now replace xinv -> 1/x, yyx -> y/x^2
        aipol := full_switch_in_EC_seq([ PolynomialRepresentative(a) : a in tai ]);
        bipol := full_switch_in_EC_seq([ PolynomialRepresentative(a) : a in tbi ]);
        point`ainfi := [ EC`F!a : a in aipol ];
        point`binfi := [ EC`F!a : a in bipol ];
        point`cinfi := [ point`ainfi[i]*point`binfi[i] : i in [1..#aipol] ];

        assert2 &and [ c in EC`Rinf : c in point`cinfi ];
        assert &+point`cinfi eq 1;
    end if;
end intrinsic;

intrinsic ainfiEC(point::ECPoint) -> SeqEnum
    {}
    Calculate_ainfi(~point);
    return point`ainfi;
end intrinsic;

intrinsic binfiEC(point::ECPoint) -> SeqEnum
    {}
    Calculate_ainfi(~point);
    return point`binfi;
end intrinsic;

intrinsic cinfiEC(point::ECPoint) -> SeqEnum
    {}
    Calculate_ainfi(~point);
    return point`cinfi;
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                P0, Pinf -> Weil Divisor                        //
//                                                                //
////////////////////////////////////////////////////////////////////

function Pinf_into_F(EC, Pinf)
    gens := Generators(Pinf);
    gens := [ PolynomialRepresentative(g) : g in gens ];
    gens := full_switch_in_EC_seq(gens);
    gens := [ EC`F!g : g in gens ];
    PinfF := &+ [ g*EC`Rinf : g in gens ];
    // gens := [ EC`Rinf!EC`F!g : g in gens ];
    // PinfF := ideal< EC`Rinf | gens >;
    return PinfF;
end function;

intrinsic P0infToWeilDiv(~point::ECPoint : overwrite := false)
    {}
    assert HasAttribute(point, "P0");
    // D := Divisor(point`P0, point`Pinf);
    // This does now work anymore, since I now have Pinf as a subset of Finv, not F
    // So we need to convert...
    PinfF := Pinf_into_F(point`Parent, point`Pinf);
    D := Divisor(point`P0, PinfF);
    if HasAttribute(point, "WeilDiv") then
        // IsPrincipal(D - point`WeilDiv);
        if overwrite then
            assert IsPrincipal(point`WeilDiv - D);
            point`WeilDiv := D;
        else
            // I0, Iinf := Ideals(D);
            // II0, IIinf := Ideals(point`WeilDiv);
            // I0 eq II0;
            // Iinf eq IIinf;
            assert point`WeilDiv eq D;
            printf "Checked\n";
        end if;
    else
        point`WeilDiv := D;
    end if;
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                P0, Pinf <-> Cartier Divisor                    //
//                                                                //
////////////////////////////////////////////////////////////////////

/*
k := Rationals();
a := -5793471; b := 2311690050;
EC := CreateECD(k, k!a, k!b);
E := EllipticCurve([a,b]);
G, g := MordellWeilGroup(E);
p := g(G.1);
point := CreateECPoint(p);
P0infEC(~point);
P0infToCatDiv(~point);
CatDivToCatDivA0Ainf(~point);
point;
*/

intrinsic P0infToCatDiv(~point::ECPoint)
    {}
    EC := point`Parent;
    A := EC`X`A0inf;
    a0i := CoerseList(A, PolynomialRepresentative(a0iEC(point)));
    b0i := CoerseList(A, PolynomialRepresentative(b0iEC(point)));
    c0i := CoerseList(A, PolynomialRepresentative(c0iEC(point)));
    ainfi := CoerseList(A, PolynomialRepresentative(ainfiEC(point)));
    binfi := CoerseList(A, PolynomialRepresentative(binfiEC(point)));
    cinfi := CoerseList(A, PolynomialRepresentative(cinfiEC(point)));
    
    U := [* cinfi, c0i *];
    x0i := [* FractionSetDenum(A, a0i[i], [c0i[i]], [1], b0i[i], [0]) : i in [1..#a0i] *];
    xinfi := [* FractionSetDenum(A, ainfi[i], [cinfi[i]], [1], binfi[i], [0]) : i in [1..#ainfi] *];
    Elm := [* xinfi, x0i *];
    D := CreateCartierDivisor(U, Elm);
    // [ D`Cover[2][i] eq D`Element[2][i]`Denominators[1] : i in [1..#D`Cover[1]] ];
    // point`CatDiv := D;
    if HasAttribute(point, "CatDiv") then
        // assert point`CatDiv eq D;
        assert EqualInRefinement(point`CatDiv, D, EC`X);
        printf "Checked\n";
    else
        point`CatDiv := D;
    end if;
end intrinsic;

intrinsic CatDivToCatDivA0Ainf(~point::ECPoint)
    {}
    assert HasAttribute(point, "CatDiv");
    D := point`CatDiv;
    X := point`Parent`X;
    Uinf := ShiftCoverIntoAinf(D`Cover, X)[1];
    U0 := ShiftCoverIntoA0(D`Cover, X)[2];
    U := [* Uinf, U0 *];
    EE := D`Element;
    Einf := [* ShiftFractionIntoAinf(e, X) : e in EE[1] *];
    E0 := [* ShiftFractionIntoA0(e, X) : e in EE[2] *];
    E := [* Einf, E0 *];
    DD := CreateCartierDivisor(U, E);
    point`CatDivA0Ainf := DD;
end intrinsic;

/*
Theory: Diss, Inv(R) \cong Div(X);
*/
intrinsic HalfDivisorToIdeal(D::CartierDivisor, A::RngMPolRes, P::RngMPol, I::RngMPol) -> RngMPol, RngElt
    {}
    U := D`Cover;
    xi := D`Element;
    yi := [* RemoveDenominator(xi[i], U[i]) : i in [1..#xi] *];
    // I do not understand why I need to use a list here..
    // Even [ d : d in D[2] ]; breaks, which is weird..
    bi := [ TotalDenominator(y) : y in yi ];
    b := &* bi; // Better: Take the LCM!!!
    if #bi eq 1 then
        b_div_bi := [ A!1 ];
    else
        b_div_bi := [ &*RemoveEntry(bi, i) : i in [1..#xi] ]; // b_div_bi[i] = b/bi;
    end if;
    ai := [ yi[i]`Numerator*b_div_bi[i] : i in [1..#yi] ]; // ai/b = yi

    PP := PolynomialRing(BaseRing(P), Rank(P), "grevlex");
    II := ideal< PP | Generators(I)>;

    IiP := [ Saturation( ideal< PP | PP!P!ai[i] > + II, ideal< PP | PP!P!U[i] > ) : i in [1..#ai] ];
    IPP := &meet IiP;
    IP := ideal< P | Generators(IPP) >;
    return IP, b;
end intrinsic;

/*
Test:
k := Rationals();
a := -5793471; b := 2311690050;
EC := CreateECD(k, k!a, k!b);
E := EllipticCurve([a,b]);
G, g := MordellWeilGroup(E);
p := g(G.1);
// p := E![0,1,0];
point := CreateECPoint(p);
P0infToCatDiv(~point);
CatDivToCatDivA0Ainf(~point);
CatDivToP0inf(~point);
*/
intrinsic CatDivToP0inf(~point::ECPoint)
    {}
    // Dinf := [* D[1][1], D[2][1] *];
    CatDivToCatDivA0Ainf(~point);
    D := point`CatDivA0Ainf;
    EC := point`Parent;
    X := EC`X;

    Dinf := CreateCartierDivisor( D`Cover[1], D`Element[1] );
    Iinf, binf := HalfDivisorToIdeal( Dinf, X`Ainf, X`Pinf, X`Iinf );
    // D0 := [* D[1][2], D[2][2] *];
    D0 := CreateCartierDivisor( D`Cover[2], D`Element[2] );
    I0, b0 := HalfDivisorToIdeal( D0, X`A0, X`P0, X`I0 );

    // These ideals are given over the polynomial ring. We need to turn them into ideals of R_0 and R_inf
    // I now want Pinf to be in Finv, not F!
    R0 := EC`R0;
    RRinf := EC`RRinf;

    if EC`X`Power eq 1 then
        xx0 := R0!BaseRing(R0).1;
        yy0 := R0!R0.2;
        xxinf := RRinf!BaseRing(RRinf).1;
        yyinf := RRinf!RRinf.2;
        // xxinf := Rinf!(1 / xx0);
        // yyinf := Rinf!Rinf.2;
    else
        xx0 := R0.2;
        yy0 := R0.1;
        xxinf := RRinf.2;
        yyinf := RRinf.1;
    end if;

    gens0 := [ Evaluate(f, [yy0, xx0]) : f in Generators(I0) ];
    gensinf := [ Evaluate(f, [yyinf, xxinf]) : f in Generators(Iinf) ];
    bb0 := Evaluate(X`A0!b0, [yy0, xx0]);
    bbinf := Evaluate(X`Ainf!binf, [yyinf, xxinf]);

    if EC`X`Power eq 1 then
        II0 := ideal< R0 | gens0 > / bb0;
        IIinf := ideal< RRinf | gensinf > / bbinf;
    else
        II0 := [* ideal< R0 | gens0 >, bb0*];
        IIinf := [*ideal< RRinf | gensinf >, bbinf*];
    end if;

    if HasAttribute(point, "P0") then
        assert point`P0 eq II0;
        assert point`Pinf eq IIinf;
        printf "Checked\n";
    else
        point`P0 := II0;
        point`Pinf := IIinf;
        if EC`X`Power eq 1 then
            Calculate_a0i(~point);
            Calculate_ainfi(~point);
        end if;
    end if;
end intrinsic;


////////////////////////////////////////////////////////////////////
//                                                                //
//                 Comparing Cartier Divisors                     //
//                                                                //
////////////////////////////////////////////////////////////////////

/*
Given a Cartier Divisors 'D' and a element 'f' of the function field,
such that D = Div(f) as Cartier Divisors, calculate a Cartier Divisor E
of units, such that D*E = Div(f) in the representation
*/

/*
Test 1:
k := Rationals();
a := -5793471; b := 2311690050;
EC := CreateECD(k, k!a, k!b);
X := EC`X;
E := EllipticCurve([a,b]);
G, g := MordellWeilGroup(E);

p := g(G.1);
point := CreateECPoint(p,EC);
PointToWeilDivisor(~point);
PointToP0inf(~point);
P0infToCatDiv(~point);
CatDivToCohomology(~point);
a := point`CohomElt;

is_princ, f := IsPrincipal(2*point`WeilDiv);
assert is_princ;

D := point`CatDiv;
DD := D*D;
DDiff := DifferenceToPrincipalDivisor(DD, f, EC);
aDiff := CatDivToC0(DDiff, EC);
a*a eq Inverse(CDerivative(aDiff));
*/

/*
Test 2:
k := Rationals();
a := -5793471; b := 2311690050;
EC := CreateECD(k, k!a, k!b);
X := EC`X;
E := EllipticCurve([a,b]);
G, g := MordellWeilGroup(E);
// p1 := g(G.1);
// p2 := g(G.2);
p3 := g(G.3);

p := 2*p3;
point3 := CreateECPoint(p3, EC);
point := CreateECPoint(p,EC);

PointToP0inf(~point);
PointToWeilDivisor(~point);
P0infToCatDiv(~point);

PointToP0inf(~point3);
PointToWeilDivisor(~point3);
P0infToCatDiv(~point3);


qoint, qoint3 := CommonRefinementCatDiv(point, point3);
CatDivToP0inf(~qoint);
P0infToWeilDiv(~qoint);
WeilDivToPoint(~qoint);
CatDivToCohomology(~qoint);
a := qoint`CohomElt;
assert qoint`p eq p;

CatDivToP0inf(~qoint3);
P0infToWeilDiv(~qoint3);
WeilDivToPoint(~qoint3);
CatDivToCohomology(~qoint3);
a3 := qoint3`CohomElt;
assert qoint3`p eq p3;

// This is good!
qoint`WeilDiv eq point`WeilDiv;
qoint3`WeilDiv eq point3`WeilDiv;
is_princ, f := IsPrincipal(point`WeilDiv - 2*point3`WeilDiv);
is_princ, ff := IsPrincipal(qoint`WeilDiv - 2*qoint3`WeilDiv);
assert is_princ;

DD := qoint`CatDiv * qoint3`CatDiv^-2;
E := DifferenceToPrincipalDivisor(DD, f , EC);
aE := CatDivToC0(E, EC);

a eq a3*a3*Inverse(CDerivative(aE));
// This is true!!!
*/

intrinsic DifferenceToPrincipalDivisor(D::CartierDivisor, f::FldFunElt, EC::EllipticCurveWithData) -> CartierDivisor
    {}
    U := D`Cover;
    X := EC`X;

    Elm := [* [**], [**] *];
    for i in [1..2] do
        Pi := i eq 1 select X`Pinf else X`P0;
        Ii := i eq 1 select X`Iinf else X`I0;
        for j in [1..#U[i]] do
            // u := D`Element[i][j]^-1*FToA0inf(EC, f);
            u := D`Element[i][j]^-1; // Why do I take the inverse?
            // RemoveInverse(~u);
            num := u`Numerator;
            invnum := u`InvNumerator;
            numF := A0infToF(EC, u`Numerator)*f;
            invnumF := A0infToF(EC, u`InvNumerator)*f^-1;
            num := FToA0inf(EC, numF);
            invnum := FToA0inf(EC, invnumF);
            u`Numerator := num;
            u`InvNumerator := invnum;
            assert2 TestInverse(u);
            // uu := ShiftFractionIntoAi(u, X, i);
            // CalculateInverse(~uu, Pi, Ii);
            // uu := ShiftFractionFromAi(uu, X, i);
            // ReducePowers(u, [0], X); // This is hack, to get around the testing with the keys...
            // Problem: It does not work as intended
            RemoveSuperfluousDenominators(~u);
            Elm[i][j] := u;
        end for;
    end for;
    return CreateCartierDivisor(U, Elm);
end intrinsic;

intrinsic DifferenceToPrincipalDivisor(point::ECPoint, f::FldFunElt) -> ECPoint
    {}
    DDiff := DifferenceToPrincipalDivisor(point`CatDiv, f, point`Parent);
    return CreateECPoint(DDiff, point`Parent);
end intrinsic;

intrinsic CatDivToC0(D::CartierDivisor, EC::EllipticCurveWithData : checks := true, check_numerators := true) -> CChainElt
    {}
    X := EC`X;
    A0inf := X`A0inf;
    U := D`Cover;
    C := New(CechChain); C`Cover := U; C`Curve := X; C`Power := 0; C`Type := "mult"; C`Localisation := false;
    elm := AssociativeArray();
    for key in KeysOfCover(U, 1) do
        elm[key] := GetDenominator(D`Element, key[1]);
    end for;
    aC := CreateCChainElt(C, elm : check_numerators := check_numerators, checks := checks);
    return aC;
end intrinsic;

intrinsic CatDivToC0(point::ECPoint) -> CChainElt
    {}
    return CatDivToC0(point`CatDiv, point`Parent);
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//           Common Refinement Cartier Divisors                   //
//                                                                //
////////////////////////////////////////////////////////////////////

/*
Given two points with Cartier Divisors, shift the Cartier  Divisors into a common refinement
All other Data is deleted
*/
intrinsic CommonRefinementCatDiv(point1::ECPoint, point2::ECPoint) -> ECPoint, ECPoint
    {}
    D1 := point1`CatDiv;
    D2 := point2`CatDiv;
    U12, sig1, sig2 := CommonRefinement(point1`Parent`X, D1`Cover, D2`Cover);
    E1 := PassingToRefinement(D1, U12, sig1);
    E2 := PassingToRefinement(D2, U12, sig2);

    // assert point1`Parent eq point2`Parent
    return CreateECPoint(E1, point1`Parent), CreateECPoint(E2, point1`Parent);
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                 Cartier Divisor <-> Cohomology                 //
//                                                                //
////////////////////////////////////////////////////////////////////

function change_fraction_ring(A, f)
    num := A!PolynomialRepresentative(f`Numerator);
    invnum := A!PolynomialRepresentative(f`InvNumerator);
    denoms := [ A!PolynomialRepresentative(d) : d in f`Denominators ];
    return FractionSetDenum(A, num, denoms, f`Powers, invnum, f`InvPowers);
end function;

intrinsic CatDivToCohomology(~point::ECPoint : overwrite := false)
    {}
    assert HasAttribute(point, "CatDiv");
    EC := point`Parent;
    X := EC`X;
    A0inf := X`A0inf;

    // UU := [* [A0inf!PolynomialRepresentative(u) : u in U[1]], [A0inf!PolynomialRepresentative(u) : u in U[2]] *];
    // xxi := [* [* change_fraction_ring(A0inf, b) : b in xi[1] *], [* change_fraction_ring(A0inf, b) : b in xi[2] *] *];
    D := point`CatDiv;
    U := D`Cover;
    xxi := D`Element;

    C := New(CechChain); C`Cover := U; C`Curve := EC`X; C`Power := 1; C`Type := "mult"; C`Localisation := false;
    elm := AssociativeArray();
    for key in KeysOfCover(U, 2) do
        elm[key] := GetDenominator(xxi, key[2])*GetDenominator(xxi, key[1])^-1;
        ReducePowers(elm[key], key, X);
        RemoveSuperfluousDenominators(~elm[key]);
    end for;
    // // test
    // for key in KeysOfCover(U, 2) do
    //     "--------------------";
    //     key;
    //     elm[key] eq a`Element[key];
    //     // elm[key];
    //     // a`Element[key];
    //     // elm[key]`Denominators;
    //     // elm[key]`Powers;
    //     // GetDenominators(U, key);
    //     // a`Element[key]`Denominators;
    //     // a`Element[key]`Powers;
    //     IsSubsetSet(elm[key]`Denominators,GetDenominators(U, key));
    // end for;
    aC := CreateCChainElt(C, elm : check_numerators := true);
    assert2 IsCBoundary(aC);
    if (not overwrite) and HasAttribute(point, "CohomElt") then
        assert aC eq point`CohomElt;
        printf "Checked\n";
    else
        point`CohomElt := aC;
    end if;
end intrinsic;

intrinsic CohomologyToDivisor(a::CChainElt, EC::EllipticCurveWithData) -> ECPoint
    {}
    assert a`Parent`Curve eq EC`X;
    U := a`Parent`Cover;
    min := #U[1];
    X := a`Parent`Curve;
    A0inf := X`A0inf;

    D1 := [];
    for j in [1..#U[1] - 1] do
        Append(~D1, a`Element[[-min, -j]]);
    end for;

    D1[min] := FractionSetDenum( A0inf, A0inf!1, [], [], A0inf!1, [] );

    D2 := [];
    for j in [1..#U[2]] do
        Append(~D2, a`Element[[-min, j]]);
    end for;

    D := [* D1, D2 *];

    CatDiv := CreateCartierDivisor(U, D);
    // point := CreateECPoint(CatDiv, X);
    point := CreateECPoint(CatDiv, EC);
    point`CohomElt := a;

    return point;
end intrinsic;

intrinsic CohomologyToDivisor(a::CChainElt) -> ECPoint
    {}
    EC := CreateECD(a`Parent`Curve);
    return CohomologyToDivisor(a, EC);
end intrinsic;


////////////////////////////////////////////////////////////////////
//                                                                //
//                       Point -> ECPoint                         //
//                                                                //
////////////////////////////////////////////////////////////////////

intrinsic PointToCatDiv(p::PtEll, EC::EllipticCurveWithData) -> ECPoint
    {}
    point := CreateECPoint(p, EC);
    PointToWeilDivisor(~point);
    PointToP0inf(~point);
    P0infToCatDiv(~point);
    return point;
end intrinsic;

intrinsic PointToECPointComplete(p::PtEll, EC::EllipticCurveWithData) -> ECPoint
    {}
    point := CreateECPoint(p, EC);
    PointToWeilDivisor(~point);
    PointToP0inf(~point);
    P0infToCatDiv(~point);
    CatDivToCohomology(~point);
    return point;
end intrinsic;

intrinsic DInfToCatDiv(EC::EllipticCurveWithData) -> ECPoint
    {}
    point := CreateECPoint(EC`DInf, EC);
    point`p := EC`E![0,1,0];
    point`P0 := 1*EC`R0;
    point`Pinf := EC`kx.1*EC`RRinf + EC`Finv.1*EC`RRinf;
    Calculate_a0i(~point);
    Calculate_ainfi(~point);
    P0infToCatDiv(~point);
    // CatDivToCohomology(~point);
    return point;
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//            Combining Mordell-Weil and Cohomology               //
//                                                                //
////////////////////////////////////////////////////////////////////

procedure fix_denominators_CatDiv(~Db, i, j, X)
    test := Copy(Db`Element[i][j]);
    if not Db`Cover[i][j] in Db`Element[i][j]`Denominators then
        Append(~Db`Element[i][j]`Denominators, Db`Cover[i][j]);
        Append(~Db`Element[i][j]`Powers, 0);
        Append(~Db`Element[i][j]`InvPowers, 0);
    end if;

    u := Db`Element[i][j]`Numerator;
    uinv := Db`Element[i][j]`InvNumerator;
    den := LCM([Denominator(c) : c in Coefficients(X`P0inf!u)]);
    den := LCM([den] cat [Denominator(c) : c in Coefficients(X`P0inf!uinv)]);
    den_fact := den;
    if i eq 1 then
        den_fact := den / (BaseRing(X`P0inf).1)^Degree(den);
    end if;

    if den_fact eq 1 and #Db`Element[i][j]`Denominators eq 1 then
        return;
    end if;

    if den_fact ne 1 then
        assert3 TestInverse(Db`Element[i][j]);
        den_fact := X`A0inf!den_fact;
        Db`Element[i][j]`Numerator *:= den_fact;
        Db`Element[i][j]`InvNumerator *:= den_fact;
        Append(~Db`Element[i][j]`Denominators, den_fact);
        Append(~Db`Element[i][j]`Powers, 1);
        Append(~Db`Element[i][j]`InvPowers, 1);
        assert3 TestInverse(Db`Element[i][j]);
    end if;

    assert2 PolyInAi(Db`Element[i][j]`Numerator, X, i);
    u := ShiftFractionIntoAi(Db`Element[i][j], X, i);
    pos := Position(Db`Element[i][j]`Denominators, Db`Cover[i][j]);
    Pi := i eq 1 select X`Pinf else X`P0;
    Ii := i eq 1 select X`Iinf else X`I0;
    assert3 pos ne 0;
    MakeDenominatorSuperfluous(~u, Pi, Ii, pos);
    Db`Element[i][j] := ShiftFractionFromAi(u, X, i);

    assert3 Db`Element[i][j] eq test;
end procedure;

/*
k := Rationals();
a := -592299; b := 164014362; // (Z * ) Z / 4Z * Z
EC := CreateECD(k, k!a, k!b);
X := EC`X;
///////////////////////////////
k := Rationals();
a := 22308; b := -178976; // (Z * ) Z / 4Z
EC := CreateECD(k, k!a, k!b);
X := EC`X;

GensToComplete(~EC);
gens := EC`Generators;

lambda_gen := [Random([-5..5]) : _ in [1..#gens]];
lambda_gen;
a := UnitChain(gens[1]`CohomElt);
for i in [1..#gens] do
    a *:= gens[i]`CohomElt^lambda_gen[i];
end for;

lambda, b, point := CohomologyCoordinatesFull(a, EC);
lambda_gen; lambda; 

aa := UnitChain(gens[1]`CohomElt);
for i in [1..#gens] do
    aa *:= gens[i]`CohomElt^lambda[i];
end for;
a eq aa;
a eq aa*CDerivative(b);


////////////////////////////////////////////////////////////////
// Test for finite Field...
pp := 17;
k := GF(pp);
SetSeed(3347);
a := Random(k); b := Random(k);

EC := CreateECDFiniteField(k,a,b);
G := EC`G;
g := EC`g;

GensToComplete(~EC);
gens := EC`Generators;

gensC := [* g`CohomElt : g in gens *];

lambda_gen := [ Random([-20..20]) : _ in [1..#gens] ];
// lambda_gen := [-20,-20]; // This fails..., maybe to high...

a := LinearCombinationPowers(lambda_gen, gensC);
lambda, b, point := CohomologyCoordinatesFull(a, EC);
lambda_gen; lambda;
[ lambda_gen[i] - lambda[i] : i in [1..#lambda] ];
*/

intrinsic CohomologyCoordinatesFull(a::CChainElt, EC::EllipticCurveWithData) -> SeqEnum[RngIntElt], CChainElt, ECPoint
    {}
    point := CohomologyToDivisor(a, EC);
    CatDivToP0inf(~point);
    P0infToWeilDiv(~point);
    WeilDivToPoint(~point);
    if IsFinite(EC`k) then
        lambda := CoordinatesMordellWeil(point`WeilDiv, EC);
    else
        lambda := [point`Degree] cat CoordinatesMordellWeil(point`p, EC);
    end if;
    gens := EC`Generators;
    X := EC`X;

    // aa := UnitChain(gens[1]`CohomElt);
    aa := UnitChain(a);
    if lambda ne [ 0 : _ in lambda] then
        for i in [1..#gens] do
            aa *:= gens[i]`CohomElt^lambda[i];
        end for;
    end if;

    is_princ, f := IsPrincipal(point`WeilDiv - &+[ lambda[i]*gens[i]`WeilDiv : i in [1..#gens] ]);
    assert is_princ;

    D := point`CatDiv;
    if lambda ne [ 0 : _ in lambda] then
        for i in [1..#gens] do
            D *:= gens[i]`CatDiv^-lambda[i];
        end for;
    end if;

    Db := DifferenceToPrincipalDivisor(D, f, EC);

    for i in [1,2] do
        for j in [1..#Db`Element[i]] do
            fix_denominators_CatDiv(~Db, i, j, X);
        end for;
    end for;

    b := CatDivToC0(Db, EC);
    assert3 a eq aa*CDerivative(b^-1);

    return lambda, b^-1, point;
end intrinsic;

intrinsic CohomologyCoordinates(a::CChainElt, EC::EllipticCurveWithData) -> SeqEnum[RngIntElt]
    {}
    point := CohomologyToDivisor(a, EC);
    CatDivToP0inf(~point);
    P0infToWeilDiv(~point);
    WeilDivToPoint(~point);
    if IsFinite(EC`k) then
        lambda := CoordinatesMordellWeil(point`WeilDiv, EC);
    else
        lambda := [point`Degree] cat CoordinatesMordellWeil(point`p, EC);
    end if;
    return lambda;
end intrinsic;

intrinsic GensToComplete(~EC::EllipticCurveWithData)
    {}
    if IsFinite(EC`k) then
        gens := [* CreateECPoint(gen, EC) : gen in EC`GeneratorsInE *];
        // Ppinf := EC`kx.1*EC`RRinf + EC`Finv.1*EC`RRinf; // Why is this here?
        for i in [1..#gens] do
            WeilDivToP0inf(~gens[i]);
            P0infToCatDiv(~gens[i]);
        end for;
    else
        gens := [* DInfToCatDiv(EC) *] cat [* PointToCatDiv(p, EC) : p in EC`GeneratorsInE *];
    end if;
    for i in [1..#gens] do
        CatDivToCohomology(~gens[i]);
    end for;
    EC`GeneratorNotRefined := [* Copy(g) : g in gens *];

    Ui := [ g`CatDiv`Cover : g in gens ];
    U, sig_i := CommonRefinement(EC`X, Ui);
    for i in [1..#gens] do
        gens[i]`CatDiv := PassingToRefinement(gens[i]`CatDiv, U, sig_i[i]);
        CatDivToCohomology(~gens[i] : overwrite := true);
        end for;
    EC`Generators := gens;
end intrinsic;

/*
Given
    - GensToComplete executed
    - i, such that the i-th generator p of the Mordell-Weil group is a torsion element
    - r, such that p^r = 0 (implicit)
    - a the C-Representation of p (implicit)
Calculate
    - b, such that a^r = db
*/
intrinsic TorsionToC0(EC::EllipticCurveWithData, i::RngIntElt : late_refinement := true) -> CChainElt, RngIntElt
    {}
    if late_refinement then
        point := EC`GeneratorNotRefined[i];
    else
        point := EC`Generators[i];
    end if;

    if IsFinite(EC`k) then
        r := Order(EC`GeneratorsMW[i]);
    else
        if i eq 1 then
            C := New(CechChain); C`Cover := point`CatDiv`Cover; C`Curve := EC`X; C`Power := 0; C`Type := "mult"; C`Localisation := false;
            return UnitChain(C), 0;
        end if;
        r := Order(EC`GeneratorsMW[i-1]);
        // -1, since the fist in EC`Generators is the infinite point
    end if;

    if r eq 0 then
        C := New(CechChain); C`Cover := point`CatDiv`Cover; C`Curve := EC`X; C`Power := 0; C`Type := "mult"; C`Localisation := false;
        return UnitChain(C), 0;
    end if;
    // assert r ne 0; // It is better to allow also non-Torsion elements, the result is then the unit-chain..

    is_princ, f := IsPrincipal(r*point`WeilDiv);
    assert2 is_princ;
    D := DifferenceToPrincipalDivisor(point`CatDiv^r, f, EC);
    b := CatDivToC0(D, EC);
    binv := b^-1;
    assert point`CohomElt^r eq CDerivative(binv);
    return binv, r;
end intrinsic;

intrinsic TorsionPowers(EC::EllipticCurveWithData, i::RngIntElt) -> RngIntElt
    {}
    if IsFinite(EC`k) then
        return Order(EC`GeneratorsMW[i]);
    else
        if i eq 1 then
            return 0;
        end if;
        return Order(EC`GeneratorsMW[i-1]);
        // -1, since the fist in EC`Generators is the infinite point
    end if;
end intrinsic;

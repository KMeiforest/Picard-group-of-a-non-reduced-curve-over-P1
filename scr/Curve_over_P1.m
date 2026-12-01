r_tradeoff := GetRTradeoff();
UseGCD := false;

intrinsic GetUseGCD() -> BoolElt
    {}
    return UseGCD;
end intrinsic;

intrinsic SetUseGCD(b::BoolElt)
    {}
    UseGCD := b;
end intrinsic;


////////////////////////////////////////////////////////////////////
//                                                                //
//                        Helper Functions                        //
//                                                                //
////////////////////////////////////////////////////////////////////

function list_associative_array(arr)
    return [* arr[key] : key in Keys(arr) *];
end function;

/*
given
    - an open cover U as above
    - a coordinate, indication an open set in U
return
    - the corresponding denominator
Note: also useful for refinement maps...
*/
function get_denominator(U, coordinate)
    if coordinate lt 0 then
        return U[1][-coordinate];
    else
        return U[2][coordinate];
    end if;
end function;

intrinsic GetDenominator(U::List, coord::RngIntElt) -> .
    {}
    return get_denominator(U, coord);
end intrinsic;

/*
given
    - an open cover U as above
    - coordinates, indicating open sets in U
return
    - the corresponding denominators
*/
/*
function get_denominators(U,coordinates)
    ret := [];
    for c in coordinates do
        if c lt 0 then
            Append(~ret,U[1][-c]);
        else
            Append(~ret,U[2][c]);
        end if;
    end for;
    return ret;
end function;
*/
function get_denominators(U,coordinates)
    return [get_denominator(U,c) : c in coordinates ];
end function;

intrinsic GetDenominators(U::List, coord::SeqEnum) -> SeqEnum
    {}
    return get_denominators(U,coord);
end intrinsic

function loc_key_maybe_assign(C)
    if IsAssigned(C, "LocalisationKey") then
        return C`LocalisationKey;
    else
        return [];
    end if;
end function;

function remove_dublicates(L);
    return SetToSequence(SequenceToSet(L));
end function;

intrinsic GetDenominators(C::CechChain, coord::SeqEnum : useloc := true) -> SeqEnum
    {}
    if Type(C`Localisation) eq BoolElt then
        return get_denominators(C`Cover, coord);
    elif Type(C`Localisation) eq SeqEnum then
        loc := C`Localisation;
    else
        loc := [C`Localisation];
    end if;
    uloc := loc;
    if not useloc then
        uloc := [];
    end if;

    if CompareRings(Parent(loc[1]), C`Curve`A0) and Minimum(coord cat loc_key_maybe_assign(C)) lt 0 then
        //return remove_dublicates( get_denominators(C`Cover, coord) cat [Parent(loc[1]).2] cat loc );
        return get_denominators(C`Cover, coord) cat [Parent(loc[1]).2] cat uloc;
    elif CompareRings(Parent(loc[1]), C`Curve`Ainf) and Maximum(coord cat loc_key_maybe_assign(C)) gt 0 then
        //return remove_dublicates( get_denominators(C`Cover, coord) cat [Parent(loc[1]).2] cat loc );
        return get_denominators(C`Cover, coord) cat [Parent(loc[1]).2] cat uloc;
    end if;
    return get_denominators(C`Cover, coord) cat uloc;
end intrinsic;

intrinsic GetDenominators(a::CChainElt, coord::SeqEnum : useloc := true) -> SeqEnum
    {}
    return GetDenominators(a`Parent, coord : useloc := useloc);
end intrinsic;

intrinsic GetDenominators(C::DCechChain, coord::SeqEnum) -> SeqEnum
    {}
    return GetDenominators(C`CoverU, coord[1]) cat GetDenominators(C`CoverV, coord[2]);
end intrinsic;

intrinsic GetDenominators(a::DCChainElt, coord::SeqEnum) -> SeqEnum
    {}
    return GetDenominators(a`Parent, coord);
end intrinsic;

function get_total_denominator_cover(U,coordinates)
    return &*get_denominators(U,coordinates);
end function;

// given an open cover U (as defined above), and an positive integer p
// return the set { [c1,...,cp] } with [c1,...,cp] ordered subset of [-#U[1],...,-1,1,...,#U[2]]
// better name would be 'keys' or something, but I am afaid to change the name...
function subsets(U,p)
    S := SequenceToSet([-i : i in [1..#U[1]]] cat [1..#U[2]]);
    Sub := Subsets(S,p);
    Sub_seq := { Sort(SetToSequence(s)) : s in Sub };
    return Sub_seq;
end function;

intrinsic KeysOfCover(U::List, p::RngIntElt) -> SetEnum
    {}
    return subsets(U, p);
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                     Attribute declarations                     //
//                                                                //
////////////////////////////////////////////////////////////////////

// Note: CurveOverP1 is now separately defined, in 'Coefficient_rings'..
// I now have to make sure that everything works with the new type.........
// declare type CurveOverP1;

// declare attributes CurveOverP1:
//    A0inf; // It is easier for now just to work with this, but more data would be more precise...
    /*A0,
    B0,
    Ainf,
    Binf,
    M;  // Transformation Matrix
    */

declare type CechChain[CChainElt];

declare attributes CechChain:
    Cover, Curve, Power, Type, Localisation,
    LocalisationKey, MapFromStandard, BasisH1, BasisH1NX; // LiftOfBasisH1;
    // TODO: Type is maybe bad, because Magma has the function Type()... Replace this...

declare attributes CChainElt:
    Parent, Element, StandardRep, Powers;

////////////////////////////////////////////////////////////////////
//                                                                //
//                       Checks                                   //
//                                                                //
////////////////////////////////////////////////////////////////////

intrinsic FractionBaseRing(C::CechChain) -> Rng
    {}
    if Type(C`Localisation) eq BoolElt then
        BR := C`Curve`A0inf;
    elif Type(C`Localisation) eq SeqEnum then
        BR := Parent(C`Localisation[1]);
    else
        BR := Parent(C`Localisation);
    end if;
    return BR;
end intrinsic;

intrinsic FractionBaseRing(a::CChainElt) -> Rng
    {}
    return FractionBaseRing(a`Parent);
end intrinsic;

// chech if all open sets which are needed are considered 
intrinsic CheckCompleteness(a::CChainElt) -> BoolElt
    {}
    return Keys(a`Element) eq subsets(Parent(a)`Cover, Parent(a)`Power + 1);
end intrinsic;

intrinsic CheckCC(C::CechChain) -> Bool
    {}
    // tb := GetTraceback();
    // SetTraceback(false);
    // try
        require CheckCurve(C`Curve) : "The curve is wrong";
        require CheckCover(C`Curve, C`Cover, FractionBaseRing(C)) : "The Cover is wrong"; // This take (relatively) a lot of time...
        require (C`Power in Integers()) and (C`Power ge 0) : "The power is wrong";
        require (C`Type eq "add") or (C`Type eq "mult") : "The type is wrong";
        require IsAssigned(C, "Localisation") : "No Localisation";
        // SetTraceback(tb);
        return true;
    // catch e
        // SetTraceback(tb);
        // return false;
    // end try;
end intrinsic;

// changes the given a, does not have an output
intrinsic SortCCElt(a::CChainElt)
    {}
    for key in Keys(a`Element) do
        if not IsSubsetSet(a`Element[key]`Denominators, GetDenominators(a, key)) then
            // "In SortCCElt";
            // key;
            // a`Element[key]`Denominators;
            // a`Element[key]`Powers;
            // GetDenominators(a, key);
            require IsSubsetSet(a`Element[key]`Denominators, GetDenominators(a, key)) : "a has too many denominators";
        end if;
        // require IsSubsetSet(a`Element[key]`Denominators, GetDenominators(a, key)) : "a has too many denominators";
        a`Element[key] := ExpandDenominators(a`Element[key], GetDenominators(a,key));
    end for;
end intrinsic;

// function fraction_base_polynomial_ring(a);
//     if CompareRings(FractionBaseRing(a), Curve(a)`A0inf) then
//         return Curve(a)`P0inf;
//     elif CompareRings(FractionBaseRing(a), Curve(a)`A0) then
//         return Curve(a)`P0;
//     elif CompareRings(FractionBaseRing(a), Curve(a)`Ainf) then
//         return Curve(a)`Pinf;
//     else
//         error "someting is really wrong..";
//     end if;
// end function;

// This changes a;
intrinsic FixDenominators(a::CChainElt)
    {}
    //aold := Copy(a : checks := false);
    aold := Copy(a : checks := false);
    for key in Keys(a`Element) do
        denoms := GetDenominators(a, key);
        denoms_a := a`Element[key]`Denominators;
        for i in [1..#denoms_a] do
            pos, pow := FindMulPowerInList(a`Parent`Curve`P0inf!denoms_a[i], CoerseList(a`Parent`Curve`P0inf, denoms));
            // pos, pow := FindMulPowerInList(fraction_base_polynomial_ring(a)!denoms_a[i], CoerseList(fraction_base_polynomial_ring(a), denoms));
            if pow ne 0 then
                a`Element[key]`Denominators[i] := denoms[pos];
                a`Element[key]`Numerator *:= BaseRing(Parent(a`Element[key])`BaseRing).1^(pow*a`Element[key]`Powers[i]);
            end if;
        end for;
        RemoveDoubleDenominatos(a`Element[key]);
    end for;
    assert2 CheckCompleteness(a);
    assert2 a eq aold;
end intrinsic;

intrinsic CheckStandardRep(a::CChainElt) -> BoolElt
    {}
    return a eq MapFromStandard(a)(a`StandardRep[1]) - CDerivative(a`StandardRep[2]);
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                       Creation functions                       //
//                                                                //
////////////////////////////////////////////////////////////////////

// NOTE: I am starting to redo the definition of a CurveOverP!1 in 'Coefficient rings'!

function copy_ass_arr(ass)
    ret := AssociativeArray();
    for key in Keys(ass) do
        ret[key] := Copy(ass[key]);
    end for;
    return ret;
end function;

intrinsic CreateCechChain(X::CurveOverP1, Cover::List, Power::RngIntElt, Type::MonStgElt) -> CechChain
    {}
    C := New(CechChain);
    C`Curve := X;
    C`Cover := Cover;
    C`Power := 1;
    C`Type := Type;
    C`Localisation := false;
    return C;
end intrinsic;

/*
intrinsic Copy(X::CurveOverP1) -> CurveOverP1 // TODO: Take this out / Do it for the new curves???
    {}
    XX := New(CurveOverP1);
    XX`A0inf := X`A0inf;
    return XX;
end intrinsic;
*/

intrinsic Copy(C::CechChain) -> CechChain
    {}
    D := New(CechChain);
    D`Cover := C`Cover;
    D`Curve := C`Curve;
    D`Power := C`Power;
    D`Type := C`Type;
    D`Localisation := C`Localisation;
    if HasAttribute(C,"LocalisationKey") then
        D`LocalisationKey := C`LocalisationKey;
    end if;
    // if HasAttribute(C,"BasisH1") then
    //     D`BasisH1 := C`BasisH1;
    // end if;
    // if HasAttribute(C,"LiftOfBasisH1") then
    //     D`LiftOfBasisH1 := C`LiftOfBasisH1;
    // end if;

    return D;
end intrinsic;

intrinsic ChangeP(C::CechChain, n::RngIntElt) -> CechChain
    {}
    CC := Copy(C);
    CC`Power +:= n;
    return CC;
end intrinsic;

intrinsic ChangePTo(C::CechChain, n::RngIntElt) -> CechChain
    {}
    return ChangeP(C, n - C`Power);
end intrinsic;

intrinsic CreateCChainElt(C::CechChain, E::Assoc : checks := true, check_numerators := false) -> CChainElt
    {}
    a := New(CChainElt);
    // a`Parent := Copy(C);
    a`Parent := C;
    a`Element := E;
    // a`Element := copy_ass_arr(E);

    if checks then
        tb := GetTraceback();
        SetTraceback(false);
        try
            BR := FractionBaseRing(C);
            for key in Keys(E) do
                require BaseRing(E[key]) eq BR : "The element is given over the wrong ring";
            end for;
            SetTraceback(tb);
        catch e
            SetTraceback(tb);
            error "The element is given over the wrong ring";
        end try;
        require CheckCC(C) : "C is worng";
        require CheckCompleteness(a) : "The element given is incomplete";
        SortCCElt(a);
        if check_numerators then
            U := C`Cover;
            require &and[ IsPolynomialOverLaurent(U[1][i]) : i in [1..#U[1]] ] : "U[1] has bad elements";
            require &and[ IsPolynomialOverLaurent(U[2][i]) : i in [1..#U[2]] ] : "U[2] has bad elements";
        end if;
        for key in Keys(a`Element) do
            if check_numerators then
                require IsPolynomialOverLaurent(a`Element[key]`Numerator) : "Only x, x^-1 can appear";
                if Maximum(key) lt 0 then
                    require PolyInAinf( a`Element[key]`Numerator, C`Curve ) : "Elements with negative key have to be given over Ainf";
                elif Minimum(key) gt 0 then
                    require PolyInA0( a`Element[key]`Numerator, C`Curve ) : "Elements with positive key have to be given over A0";
                end if;
                if a`Parent`Type eq "mult" then
                    require IsPolynomialOverLaurent(a`Element[key]`InvNumerator) : "Only x, x^-1 can appear";
                    if Maximum(key) lt 0 then
                        // "hi"; key;
                        // a`Element[key]`InvNumerator;
                        // PolyInAinf( a`Element[key]`InvNumerator, C`Curve );
                        require PolyInAinf( a`Element[key]`InvNumerator, C`Curve ) : "InvElements with negative key have to be given over Ainf";
                    elif Minimum(key) gt 0 then
                        require PolyInA0( a`Element[key]`InvNumerator, C`Curve ) : "InvElements with positive key have to be given over A0";
                    end if;                
                end if;
            end if;
            RemoveDoubleDenominatos(a`Element[key]);
            if BR cmpeq C`Curve`A0inf then
                ReducePowers(a`Element[key], key, C`Curve);
            end if;
        end for;
    end if;

    return a;
end intrinsic;

// Do I also have to copy the element???? YES!!!
// I think I do not have to copy a`Parent, but it should not hurt...
intrinsic Copy(a::CChainElt : checks := true, check_numerators := false ) -> CChainElt
    {}
    b := CreateCChainElt(Copy(a`Parent), copy_ass_arr(a`Element) : checks := checks, check_numerators := check_numerators);
    if HasAttribute(a, "Powers") then
        b`Powers := [ Copy(p) : p in a`Powers ];
    end if;
    if HasAttribute(a, "StandardRep") then
        b`StandardRep := [* Copy(a`StandardRep[1]), Copy(a`StandardRep[2]) *];
    end if;
    return b;
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                       Map from standard cover                  //
//                                                                //
////////////////////////////////////////////////////////////////////

intrinsic CreateMapFromStandard(C::CechChain)
    {}
    assert C`Type eq "add";
    CS := Copy(C);
    CS`Cover := StandardCover(C`Curve);
    sigma := RefinementOfStandardCover(C`Curve, C`Cover);
    C`MapFromStandard := map< CS -> C | a :-> PassingToRefinement(a, C, sigma : KeepStandard := C`Power eq 1) >;
end intrinsic;

intrinsic MapFromStandard(C::CechChain) -> Map
    {}
    if not HasAttribute(C, "MapFromStandard") then
        CreateMapFromStandard(C);
    end if;
    return C`MapFromStandard;
end intrinsic;

intrinsic MapFromStandard(a::CChainElt) -> Map
    {}
    return MapFromStandard(a`Parent);
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                           Printing and parents...              //
//                                                                //
////////////////////////////////////////////////////////////////////

MaxNumStgLength := 20;

intrinsic CCToStg(a::. : full := false) -> MonStgElt
	{}
    stg := "";
    elm := a`Element;
    posmax := IntMaximum([#ListToSting(key : short := true) : key in Keys(elm) ]);
    nummax := Minimum(MaxNumStgLength, IntMaximum([#Sprint(elm[key]`Numerator) : key in Keys(elm) ]));

    powmax := 2; // length of []
    for key in Keys(elm) do
    	is_subset, _ , outpow := DenumMerge(GetDenominators(a, key), elm[key]`Denominators, elm[key]`Powers);
        assert is_subset;
        powmax := Maximum(powmax, #ListToSting(outpow : short := true));
    end for;

    for key in Keys(elm) do
        stg cat:= "\n";
    	is_subset, _ , outpow := DenumMerge(GetDenominators(a, key), elm[key]`Denominators, elm[key]`Powers);
        stg cat:= "Pos: " cat PadToLength(ListToSting(key : short := true), posmax) cat ", ";
    	numstr := Sprint(elm[key]`Numerator);
        if not full and #numstr ge MaxNumStgLength then
            numstr := numstr[1..MaxNumStgLength-3] cat "...";
        end if;
	    stg cat:= "Num: " cat PadToLength(numstr, nummax);
    	stg cat:= ", Powers: " cat PadToLength(ListToSting(outpow : short := true), powmax);
        if InverseStored(elm[key]) then
            stg cat:= ", has Inv ";
        end if;
    end for;
	return stg;
end intrinsic;



//ChatGPT
intrinsic StringCover(U::List) -> MonStgElt
    {}
    return "[" cat ListToSting(U[1]) cat ", " cat ListToSting(U[2]) cat "]";
end intrinsic;

intrinsic Print(C::CechChain)
    {}
    F := "O_X";
    if C`Type eq "mult" then
        F cat:= "*";
    end if;
    printf "C^p(U,%o): X: %o, p: %o, ", F, C`Curve, C`Power;
    if not Type(C`Localisation) eq BoolElt then
        printf "Localisation: %o,", ListToSting(C`Localisation : short := true);
    end if;
    printf "\nU: %o", StringCover(C`Cover);
end intrinsic;

intrinsic Print(a::CChainElt)
    {}
    Print(a`Parent);
    if HasAttribute(a, "StandardRep") then
        printf "\nHas Standard Representation stored";
    end if;
    printf CCToStg(a);
    // for key in Keys(a`Element) do
    //       printf "\nPos: %o, " cat ShortStgForCech(a`Element[key], GetDenominators(a, key), a`Parent`Type), PadToLength(ListToSting(key : short := true),7);
    //       // printf "%o", GetDenominators(a, key);
    // end for;
end intrinsic;

function get_E(name_E, pos)
    if pos lt 0 then
        return name_E*"_{\\inf,"*IntegerToString(pos)*"}";
    else
        return name_E*"_{0,"*IntegerToString(pos)*"}";
    end if;
end function;

function get_D(pos, name)
    ret := "D_{"*name*"_";
    if pos lt 0 then
        ret *:= "\\inf}(";
    else
        ret *:= "0}(";
    end if;
    ret *:= get_E("e",pos)*")";
    return ret;
end function;

function get_denom(outpow, key)
    if outpow eq [0,0] then
        return "1";
    end if;
    ret := "";
    if outpow[1] ne 0 then
        ret := get_E("e",key[1])*"^{"*IntegerToString(outpow[1])*"}";
    end if;

    if outpow[2] ne 0 then
        if outpow[1] ne 0 then
            ret *:= " \\cdot ";
        end if;
        ret *:= get_E("e",key[2])*"^{"*IntegerToString(outpow[2])*"} ";
    end if;
    return ret;
end function;

intrinsic LatexCChainElt(a::CChainElt : NameCurve:="S", Caption:="\\textcolor{blue}{TODO}", OneTable := false, label:="") -> MonStgElt
    {}
    U := Cover(a);
    elm := a`Element;

    ret := "";
    tab1 := "\\begin{center}
\\begin{table}[H]
\\caption{"*Caption*"}"*((label ne "") select " \\label{tab:"*label*"}" else "")*"
" * (OneTable select "" else "\\end{table}") *"
\\vspace*{-0.8cm}
 \\begin{tabularx}{\\textwidth}{X | X}
$E_0 = (e_{0,i})_i$ & $E_\\inf = (e_{\\inf,i})_i$\\\\ 
\\hline";
    for i in [1..Maximum(#U[1],#U[2])] do
        line := "";
        if i le #U[1] then
            line *:= "$"*PolyToLatex(U[1][i])*"$";
        end if;
        line *:= " & ";
        if i le #U[2] then
            line *:= "$"*PolyToLatex(U[2][i])*"$";
        end if;
        line *:= "\\\\ \n";
        tab1 *:= line;
    end for;
    tab1 *:= "\\end{tabularx}
";
    tab1 := ReplaceChar(tab1,"*","");
    ret *:= tab1;

    tab := "
\\vspace*{-0.8cm}
\\begin{tabularx}{\\textwidth}{l | X | l}
\\hline
$U$ & Numerator & Denominator\\\\ 
\\hline
\\endfirsthead
\\hline
$U$ & Numerator & Denominator\\\\ 
\\hline
\\endhead
\\hline
\\endfoot

";
// \\begin{tabular}{c|c|c} 
    for key in Keys(elm) do
        _ , _ , outpow := DenumMerge(GetDenominators(a, key), elm[key]`Denominators, elm[key]`Powers);
        aa := elm[key];
        line := "$"*get_D(key[1], NameCurve)*" \\cap "*get_D(key[2], NameCurve)*"$ & $"
        *PolyToLatex(aa`Numerator)*"$ & $"*get_denom(outpow, key)*"$ \\\\ \n";
        tab *:= line;
    end for;
    tab *:= "\\end{tabularx}
" * (OneTable select "\\end{table}" else "") *"
\\end{center}
\\addtocounter{table}{-2}
 \n\n";

    tab := ReplaceChar(tab,"*","");

    ret *:= tab;
    return ret;
end intrinsic;

intrinsic FullPrint(a::CChainElt)
    {}
   Print(a`Parent);
   for key in Keys(a`Element) do
        printf "\nPos: %o, " cat ShortStgForCech(a`Element[key], GetDenominators(a, key), a`Parent`Type : full := true), ListToSting(key : short := true);
   end for;
   printf "\n";
end intrinsic;

intrinsic Parent(a::CChainElt) -> CechChain
    {}
    return a`Parent;
    // return Copy(a`Parent);
end intrinsic;

intrinsic Power(a::CChainElt) -> RngIntElt
    {}
    return a`Parent`Power;
end intrinsic;

intrinsic Cover(a::CChainElt) -> List
    {}
    return (a`Parent`Cover);
end intrinsic;

intrinsic Curve(a::CChainElt) -> CurveOverP1
    {}
    return Copy(a`Parent`Curve);
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                    Membership and Equality                     //
//                                                                //
////////////////////////////////////////////////////////////////////

intrinsic 'eq' (X::CurveOverP1,Y::CurveOverP1) -> BoolElt
   {TODO!!!}
   return true;
end intrinsic;

intrinsic 'eq' (C::CechChain,D::CechChain) -> BoolElt
   {}
   return (C`Cover eq D`Cover) and (C`Curve eq D`Curve) and (C`Power eq D`Power) and (C`Type eq D`Type);
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                          Coersing                              //
//                                                                //
////////////////////////////////////////////////////////////////////

// TODO !!!!
// This is of course wrong, but necessary for sequences to work!!!

intrinsic IsCoercible(C::CechChain, a::CChainElt) -> BoolElt, CChainElt
	{}
	return true, a;
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                           Changing Power                       //
//                                                                //
////////////////////////////////////////////////////////////////////

// This also work for the unlifing...
function lift_cover(U, S, P)
    return [* [S!P!u : u in U[1]], [S!P!u : u in U[2]] *];
end function;

intrinsic ChangePower(C::CechChain, n : ReturnProj := false, U := false) -> CechChain, Proj
    {}
    CC := New(CechChain);
    X := ChangePower(C`Curve, n);
    // CC := Copy(C);
    CC := New(CechChain);
    CC`Power := C`Power;
    CC`Curve := X;
    if Type(U) eq BoolElt then
        CC`Cover := lift_cover(C`Cover, X`A0inf, X`P0inf);
    else
        CC`Cover := U;
    end if;
    CC`Type := C`Type;
    CC`Localisation := C`Localisation;
    if HasAttribute(C,"LocalisationKey") then
        CC`LocalisationKey := C`LocalisationKey;
    end if;

    Proj := New(ProjectionBetweenH1);

    if ReturnProj then
        if n eq -1 then
            // Proj := ProjH(C`Curve`H, CC`Curve`H);
            Proj := ProjectionDown(C`Curve);
        elif n eq 1 then
            // Proj := ProjH(CC`Curve`H, C`Curve`H);
            Proj := ProjectionDown(CC`Curve);
        else
            error "We only return projections for n = +-1";
        end if;
    end if;

    return CC, Proj;
end intrinsic;

intrinsic ChangePowerTo(C::CechChain, n : ReturnProj := false) -> CechChain, ProjectionBetweenH1
    {}
    return ChangePower(C, -C`Curve`Power + n : ReturnProj := ReturnProj);
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                           Combining                            //
//                                                                //
////////////////////////////////////////////////////////////////////

intrinsic Inverse(a::CChainElt : checks := true) -> CChainElt
    {}
    elm := AssociativeArray();
    for key in Keys(a`Element) do
        elm[key] := InverseFraction(a`Parent`Type, a`Element[key]);
    end for;
    c := CreateCChainElt(Parent(a), elm : checks := checks);
    return c;    
end intrinsic

intrinsic CombineCC(a::CChainElt, b::CChainElt : checks := true) -> CChainElt
    {}
    require Parent(a) eq Parent(b) : "a and b have to have the same parent";
    elm := AssociativeArray();
    for key in Keys(a`Element) do
        elm[key] := CombineFractions(a`Parent`Type, a`Element[key],b`Element[key]);
    end for;
    c := CreateCChainElt(Parent(a), elm : checks := checks);
    return c;
end intrinsic;

function add_standard_rep(S1,S2)
    return [* S1[1] + S2[1], S1[2] + S2[2] *];
end function;

intrinsic '+'(a::CChainElt, b::CChainElt) -> CChainElt
    {}
    require Parent(a) eq Parent(b) : "a and b have to have the same parent";
    elm := AssociativeArray();
    for key in Keys(a`Element) do
        elm[key] := a`Element[key] + b`Element[key];
    end for;
    c := CreateCChainElt(Parent(a), elm);
    if HasAttribute(a, "StandardRep") and HasAttribute(b, "StandardRep") then
        c`StandardRep := add_standard_rep(a`StandardRep, b`StandardRep);
    end if;
    return c;
end intrinsic;

intrinsic '*'(a::CChainElt, b::CChainElt) -> CChainElt
    {}
    require Parent(a) eq Parent(b) : "a and b have to have the same parent";
    elm := AssociativeArray();
    for key in Keys(a`Element) do
        elm[key] := a`Element[key]*b`Element[key];
    end for;
    c := CreateCChainElt(Parent(a), elm);
    return c;
end intrinsic;

intrinsic '^' (a::CChainElt, n::RngIntElt) -> CartierDivisor
    {}
    require a`Parent`Type eq "mult" : "^ only implemented for multiplicative CChainElt";
    if n eq 0 then
        return UnitChain(a`Parent);
    elif n gt 0 then
        return a*a^(n-1);
    else
        return Inverse(a)*a^(n+1);
    end if;
end intrinsic;


intrinsic '-'(a::CChainElt) -> CChainElt
    {}
    assert a`Parent`Type eq "add";
    ma := Inverse(a);
    if HasAttribute(a, "StandardRep") then
        ma`StandardRep := [* -a`StandardRep[1], -a`StandardRep[2] *];
    end if;
    return ma;
end intrinsic;

intrinsic '-'(a::CChainElt, b::CChainElt) -> CChainElt
    {}
    return a + -b;
end intrinsic;

intrinsic '*'(u::FldElt, a::CChainElt) -> CChainElt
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

intrinsic LinearCombinationPowers(lambda::[RngIntElt], ai::List) -> CChainElt
    {}
    assert2 #lambda eq #ai;
    a := UnitChain(ai[1]);
    for i in [1..#lambda] do
        a *:= ai[i]^lambda[i];
    end for;
    return a;
end intrinsic;

intrinsic MaxDegree(a::CChainElt) -> RngIntElt
    {}
    return IntMaximum([ IntMaximum( [ Degree( c ) : c in Coefficients(a`Element[key]`Numerator) ] ) : key in Keys(a`Element) ]);
end intrinsic

////////////////////////////////////////////////////////////////////
//                                                                //
//                    Unit Chain                                  //
//                                                                //
////////////////////////////////////////////////////////////////////

// given CechChain, create the corresponsing unit chain
intrinsic UnitChain(C::CechChain : ReturnStandardRep := false) -> CChainElt
    {}
    if ReturnStandardRep then
        CS := Domain(MapFromStandard(C));
        unit_standard := UnitChain(CS);
        return MapFromStandard(C)(unit_standard);
    else
        elm := AssociativeArray();
        for key in subsets(C`Cover, C`Power + 1) do
            //elm[key] := UnitFraction(C`Type, RingOfFractionsSetDenom(C`Curve`A0inf));
            elm[key] := UnitFraction(C`Type, RingOfFractionsSetDenom(FractionBaseRing(C)));
        end for;
        a := CreateCChainElt(C,elm); // There should be 'Copy' in there
        return a;
    end if;
end intrinsic;

// intrinsic UnitChain(a::CChainElt : use_A0inf := true) -> CChainElt
intrinsic UnitChain(a::CChainElt : ReturnStandardRep := false) -> CChainElt
    {}
    //if use_A0inf then
        return UnitChain(Parent(a) : ReturnStandardRep := ReturnStandardRep);
    //else
    //    elm := AssociativeArray();
    //    unit_fraction := UnitFraction(a`Parent`Type, BaseRing(a`Element[Random(Keys(a`Element))])); // not elegant
    //    for key in subsets(a`Parent`Cover, a`Parent`Power + 1) do
    //        elm[key] := unit_fraction;
    //    end for;
    //    a := CreateCChainElt(a`Parent, elm : checks := false); // There should be 'Copy' in there
    //    return a;       
    //end if;
end intrinsic;

intrinsic IsUnitChain(a::CChainElt) -> BoolElt
    {}
    return a eq UnitChain(a);
end intrinsic;


////////////////////////////////////////////////////////////////////
//                                                                //
//                    Comparing                                   //
//                                                                //
////////////////////////////////////////////////////////////////////

intrinsic 'eq' (C::CechChain, D::CechChain) -> BoolElt
    {}
    return (C`Cover eq D`Cover) and (C`Curve eq D`Curve) and (C`Power eq D`Power) and (C`Type eq D`Type);
end intrinsic;

intrinsic 'eq'(a::CChainElt, b::CChainElt) -> BoolElt
    {}
    ret := a`Parent eq b`Parent;
    if ret then
        ret := ret and Keys(a`Element) eq Keys(b`Element);
        if ret then
            for key in Keys(a`Element) do
                ret := ret and (a`Element[key] eq b`Element[key]);
            end for;
        end if;
    end if;
    return ret;
end intrinsic

////////////////////////////////////////////////////////////////////
//                                                                //
//                    Checking                                    //
//                                                                //
////////////////////////////////////////////////////////////////////

/*
Not necissary, since this is checked at the time of creation of an fraction with inverse
// this function checks if the stored inverse is really the inverse
function check_inverse(a)
    if a`type ne "mult" then
        error "type has to be 'mult'";
    end if;
    ret := true;
    for k in Keys(a`element) do
        ret := ret and test_inverse(a`element[k]);
    end for;
    return ret;
end function;
*/

////////////////////////////////////////////////////////////////////
//                                                                //
//                    Derivative                                  //
//                                                                //
////////////////////////////////////////////////////////////////////


/*
For a in C^i(U,OX) or OX*, calculate da
*/

intrinsic CDerivative(a::CChainElt : use_A0inf := true, checks := true) -> CChainElt
    {}
    C := a`Parent;
    type := C`Type;
    U := C`Cover;

    // Cnew := C; // Apparently, this is bad
    Cnew := Copy(C);
    Cnew`Power := C`Power + 1;

    delm := AssociativeArray();
    keys := subsets(U,Cnew`Power + 1);

    unit_fraction := UnitFraction(type, FractionBaseRing(C));
    // if use_A0inf then
    //    unit_fraction := UnitFraction(type, C`Curve`A0inf);
    // else
    //     unit_fraction := UnitFraction(type, BaseRing(a`Element[Random(Keys(a`Element))])); // not elegant
    // end if;
    for key in keys do

        delm_key := unit_fraction;
        tau := 1;
        // for key = (k1,...,kn), (da)_key is defined as sum_{i=1}^n (-1)^i a_(k1,...,hat(ki),...,kn)|U_key (additively written)
        for k in key do
            // k is the one we omit here..
            smaller_key := [ kk : kk in key | kk ne k ]; // this is (k1,...,hat(ki),...,kn)
            // get a_(k1,...,hat(ki),...,kn)
            if tau eq 1 then
                delm_key := CombineFractions(type,delm_key,a`Element[smaller_key]);
            else
                delm_key := CombineFractions(type,delm_key, InverseFraction(type,a`Element[smaller_key]));
            end if;
            tau := -1*tau;
        end for;
        delm[key] := delm_key;
    end for;

    // da := rec< chains | cover := U, curve := a`curve, power := a`power + 1, type := type, element := delm >;
    da := CreateCChainElt(Cnew, delm : checks := checks );
    //da := CreateCChainElt(Cnew, delm : checks := use_A0inf);
    //if type eq "mult" then
    //    assert check_inverse(da);
    // end if;
    return da;
end intrinsic;

/*
Given a chain a, test if da = 0 / 1
*/
intrinsic IsCBoundary(a::CChainElt) -> BoolElt
    {}
    da := CDerivative(a);
    return da eq UnitChain(da);
end intrinsic;


////////////////////////////////////////////////////////////////////
//                                                                //
//                    Antiderivative                              //
//                                                                //
////////////////////////////////////////////////////////////////////


/*
Input:
    - L sorted list of (distinct) integers
    - k an integer not in L
Return:
    - LL sorted list, made up of the integers of L and k
    - pos the position of k in LL
*/
function add_integer_to_sorted_list(L,k)
    LL := L cat [k];
    LL := Sort(LL);
    pos := Position(LL,k);
    return LL, pos;
end function;


/*
given
    - an open cover U
    - k, indication an open set Uk in U
    - a in C''_0^p(U \cap Uk, OX) (in particular, the type has to be additive...)
        . p >= 1
        . I think a can be saved as a normal chain C^p(U, OX), but we has to be a bit careful...
    - The base (polynomial) Ring Pol and the ideal I
        . for now, in the future, I would like for this to be superfluous
calculate
    - b in C^(p-1)(U \cap Uk, OX)
    - such that db = a
Notes:
    - THIS DOES NOT WORK AT THE MOMENT!!! (TODO)
Theory:
    - Diss, directly in front of Bigraded differential groups
*/
intrinsic AntiderivativeOpenSubset(a::CChainElt, k::RngIntElt) -> CChainElt
    {}
    C := Copy(a);
    assert C`Type eq "add";
    assert2 IsCBoundary(a); // Do I have to be careful because I only work with Uk instead of X?
    R := C`Curve`A0inf;

    // U := C`Cover;

    // p := C`Power;
    aelm := a`Element;
    keys := subsets(C`Cover,C`Power); // this are the keys for b, therefore no +1

    belm := AssociativeArray();

    for key in keys do
        if k in key then
            belm[key] := NumberToFraction(R!0);
        else
            akey, pos := add_integer_to_sorted_list(key,k);
            belm[key] := R!(-1)^(pos - 1)*aelm[akey];
        end if;
    end for;

    // b := rec< chains | cover := U, curve := R, power := p - 1, type := "add", element := belm >;
    C`Power := C`Power - 1;
    b := CreateCChainElt(C, belm);

    assert a eq CDerivative(b);

    return b;
end intrinsic;

/*
given
    - a ring R = P / I, where P is a polynomial ring
    - gens = [g1,...,gn] in R
    - c in R (given in P)
such that
    - c^m in < gens >_R for some m
do
    - return m and lambda, such that c^m = sum lambda_i*gi;
*/
function power_coordinates_quotient_ring(P,I,gens,c)
    // return PowerCoordinatesQuotientRing(P,I,gens,c) ???
    // "start GB Calcs";
    // Random([1..1000]);
    gens_combined := gens cat GroebnerBasis(I);
    PP := P;
    P := PolynomialRing(Rationals(),2, "grevlex");
    // I think this makes the coordinates function run much faster
    J := IdealWithFixedBasis([P!g : g in gens_combined]);
    assert2 P!c in Radical(J); // this cost a lot of time!
    m := 0;
    A := PP / I;
    while true do // this looks scary...
        //cm := P!PP!A!(c^m);
        cm := P!c^m; // for some reason, this is faster

        // try // this seems a little bit faster, but maybe more testing needed...
        //     coord := Coordinates(J,cm);
        //     ret := coord[1..#gens];
        //     return m, [PP!r : r in ret];
        // catch E
        //     ;
        // end try;
        if cm in J then
            coord := Coordinates(J,cm);
            ret := coord[1..#gens];
            // return m, ret;
            // "end GB calcs";
            return m, [PP!r : r in ret];
        end if;
        m := m + 1;
    end while;
end function;

function elm_not_sorted_key(elm, key, type)
    sorted_key, sgn := SortSignum(key);
    if sgn eq 1 then
        return elm[sorted_key];
    else
        return InverseFraction(type, elm[sorted_key]);
    end if;
end function;

function last_element(L)
    return L[#L];
end function;
/*
given:
    - A = P / I
    - (X = Spec(A_f))
    - a in C_0^p(U,OX)
        . p >= 1
return
    - b in C^{p-1}(U,OX) such that a = db
Theroy: Liu: 5.2.17
Test:
X := CreateEllipticCurveOverP1(Rationals(),1,1);
kx<x> := BaseRing(X`A0inf);
A0inf<y> := X`A0inf;
A0< y0, x0 > := X`A0;
c1 := y0 + 1;
c2 := y0 - 1;
U0 := [* [x0], [c1,c2] *];
C := New(CechChain);
C`Power := 0;
C`Cover := U0;
C`Type := "add";
C`Curve := X;

elm := AssociativeArray();
elm[[-1]] := FractionSetDenum(A0, x0*y0, [1], [3]);
elm[[1]] := FractionSetDenum(A0, x0*y0 + x0 + 1, [c1], [1]);
elm[[2]] := FractionSetDenum(A0, 2*y0 + x0^2 + 1, [c2], [2]);
a0 := CreateCChainElt(C, elm : checks := false);
a := CDerivative(a0 : use_A0inf := false);
b := AntiderivativeAffine(a, X`P0, X`I0, A0!1);
CDerivative(b : use_A0inf := false) eq a;
b eq a0; //This does not have to be true, but d(b - a0) = 0
celm := AssociativeArray();
for key in Keys(a0`Element) do
    celm[key] := b`Element[key] - a0`Element[key];
end for;
c := CreateCChainElt(C, celm : checks := false);
CDerivative(c : use_A0inf := false); //This is 0!!!
// A more complicated example:
U0 := [* [x0*y0, x0*y0 + x0^3], [c1*x0,c2*x0, x0 + 1] *];
C`Cover := U0;
elm := AssociativeArray();
elm[[-1]] := FractionSetDenum(A0, x0*y0, [x0*y0], [3]);
elm[[-2]] := FractionSetDenum(A0, x0 - y0, [x0*y0 + x0^3], [1]);
elm[[1]] := FractionSetDenum(A0, x0*y0 + x0 + 1, [c1*x0], [1]);
elm[[2]] := FractionSetDenum(A0, 2*y0 + x0^2 + 1, [c2*x0], [2]);
elm[[3]] := FractionSetDenum(A0, 2*y0 + x0^2 + 1, [x0 + 1], [3]);
a0 := CreateCChainElt(C, elm : checks := false);
a := CDerivative(a0 : use_A0inf := false);
b := AntiderivativeAffine(a, X`P0, X`I0, x0^2 + 1);
CDerivative(b : use_A0inf := false) eq a;
b eq a0; //This does not have to be true, but d(b - a0) = 0
celm := AssociativeArray();
for key in Keys(a0`Element) do
    celm[key] := b`Element[key] - a0`Element[key];
end for;
c := CreateCChainElt(C, celm : checks := false);
CDerivative(c : use_A0inf := false); //This is 0!!!
// An example on Uinf:
X := CreateEllipticCurveOverP1(Rationals(),1,1);
Ainf< yinf, xinf > := X`Ainf;
Uinf := [* [yinf + 1, yinf - 1], [xinf^2 + xinf, xinf] *];
C := New(CechChain);
C`Power := 0;
C`Cover := Uinf;
C`Type := "add";
C`Curve := X;
f := yinf + xinf^2 + xinf;
elm := AssociativeArray();
elm[[-2]] := FractionSetDenum(Ainf, xinf*yinf, [yinf - 1, f], [2,1]);
elm[[-1]] := FractionSetDenum(Ainf, xinf^2*yinf + 1, [yinf + 1, f], [1,1]);
elm[[1]] := FractionSetDenum(Ainf, xinf - yinf, [xinf^2 + xinf, f], [1,2]);
elm[[2]] := FractionSetDenum(Ainf, yinf + 1, [xinf, f], [1,1]);
aa := CreateCChainElt(C, elm : checks := false);
a := CDerivative(aa : use_A0inf := false);
b := AntiderivativeAffine(a, X`Pinf, X`Iinf, f);
*/
intrinsic AntiderivativeAffine(a::CChainElt, P::RngMPol, I::RngMPol, f::RngMPolResElt) -> CChainElt
    {}
    // if not &+Cover(a)[1] eq 1 or &+Cover(a)[1] eq 2 then
    //     &+Cover(a)[1];
    //     // a;
    // end if;
    require Power(a) gt 0 : "The power has to be at least 1";
    require IsCBoundary(a) : "da has do be 0";
    assert a`Parent`Type eq "add";
    A := P / I;
    U := Cover(a);
    copy_a := Copy(a : checks := false);
    elm := copy_a`Element;
    AeqA0 := CompareRings(A, a`Parent`Curve`A0);
    if AeqA0 then
        x_in_lockey := Minimum(a`Parent`LocalisationKey) lt 0;
    else
        x_in_lockey := Maximum(a`Parent`LocalisationKey) gt 0;
    end if;
    keys := SetToSequence( subsets(U, Power(a) + 1) );
    assert3 SequenceToSet( keys ) eq Keys(elm);
    // Check: The denominators are the ones expected, plus f...
    for key in Keys(elm) do
        // for i in [1..#key] do
        //     assert3 elm[key]`Denominators[i] eq GetDenominator(U, key[i]);
        // end for;
        assert2 SequenceToSet(elm[key]`Denominators) eq SequenceToSet(GetDenominators(a,key)); // "a has wrong denominators";
        elm[key] := ExpandDenominators(elm[key], GetDenominators(a,key));
    end for;

    // // What I do here (for example working over A0):
    // // Instead of bundeling all x0-powers into one, I need the denominator to be gi*x0, if gi defines
    // // a principal open subset of Uinf
    // for key in keys do
    //     // GetDenominators(a,key : useloc := true);
    //     // elm[key]`Denominators; GetDenominators(a,key : useloc := true);
    //     elm[key] := ExpandDenominators(elm[key], GetDenominators(a,key : useloc := true));
    //     copy_elmkey := Copy(elm[key]);
    //     assert2 not x_in_lockey or elm[key]`Denominators[#elm[key]`Denominators - 1] eq A.2;
    //     // elm[key] := ExpandDenominators(elm[key], GetDenominators(a,key : useloc := true));
    //     // pos_x := Position(elm[key]`Denominators, A.2);
    //     pos_x := A.2 in elm[key]`Denominators select #elm[key]`Denominators - 1 else 0;
    //     assert2 (not A.2 in elm[key]`Denominators) or (elm[key]`Denominators[pos_x] eq A.2) or x_in_lockey;
    //     for i in [1..#key] do
    //         if (key[i] lt 0) eq AeqA0 then
    //             // pos_key_i := Position(elm[key]`Denominators, GetDenominators(a, [key[i]])[1]);
    //             pos_key_i := i; // The denominators should be so sorted,that this  is correct...
    //             // if pos_key_i ne #a`Element[key]`Denominators then
    //                 assert2 pos_x ne 0;
    //                 pow_x := elm[key]`Powers[pos_x];
    //                 pow_gi := elm[key]`Powers[pos_key_i];
    //                 // expand the faction such that pow_x >= pow_gi:
    //                 pow_expand := Maximum(0, pow_gi - pow_x);
    //                 elm[key]`Powers[pos_x] +:= pow_expand - pow_gi;
    //                 elm[key]`Numerator *:= A.2^pow_expand;
    //                 elm[key]`Denominators[pos_key_i] *:= A.2;
    //             // else
    //             //     error "bla";
    //             // end if;
    //         end if;
    //     end for;
    //     assert2 a`Element[key] eq elm[key];
    //     // TODO: it probably would be better to use the denominator with the smalles power, instead of the first one...
    //     if pos_x ne 0 and not x_in_lockey then
    //         if AeqA0 then
    //             assert2 Minimum(key) lt 0;
    //             pos_neg := Position([Sign(k) : k in key], -1);
    //             elm[key]`Powers[pos_neg] +:= elm[key]`Powers[pos_x];
    //             elm[key]`Numerator *:= copy_elmkey`Denominators[pos_neg]^elm[key]`Powers[pos_x];
    //             // I need copy_elmkey`Denominators here, since I multiplied the one of elm with x already...
    //             elm[key]`Powers := RemoveEntry(elm[key]`Powers, pos_x);
    //             elm[key]`Denominators := RemoveEntry(elm[key]`Denominators, pos_x);
    //         else
    //             assert2 Maximum(key) gt 0;
    //             pos_pos := Position([Sign(k) : k in key], 1);
    //             elm[key]`Powers[pos_pos] +:= elm[key]`Powers[pos_x];
    //             elm[key]`Numerator *:= copy_elmkey`Denominators[pos_pos]^elm[key]`Powers[pos_x];
    //             // Same as above...
    //             elm[key]`Powers := RemoveEntry(elm[key]`Powers, pos_x);
    //             elm[key]`Denominators := RemoveEntry(elm[key]`Denominators, pos_x);
    //         end if;
    //     end if;
    //     assert2 a`Element[key] eq elm[key];
    //     // elm[key]`Denominators := a`Element[key]`Denominators; //resetting the *x in the denominators
    //     // otherwise the expansion goes haywire
    // end for;

    // TODO: This is almost the same as GluingPrincipal. Merge in a function???
    // r := IntMaximum( [ IntMaximum( Remove( elm[key]`Powers, #elm[key]`Powers ) ) : key in keys ] ); // Why do I always remove the last? Because it is f...

    rr := [* [0 : _ in [1..#U[1]]], [0 : _ in [1..#U[2]]] *];

    for key in keys do
        for i in [1..#key] do
            // assert3 elm[key]`Denominators[i] eq GetDenominator(U, key[i]);
            pow := elm[key]`Powers;
            if key[i] lt 0 then
                rr[1][-key[i]] := Maximum(rr[1][-key[i]], pow[i]);
            else
                rr[2][key[i]] := Maximum(rr[2][key[i]], pow[i]);
            end if;
        end for;
    end for;
	
	// rr;

    // r := IntMaximum([ IntMaximum(SelectByKey(elm[key]`Powers, key, AeqA0)) : key in keys ]);
    // r := IntMaximum( [ IntMaximum( elm[key]`Powers ) : key in keys ] );
    assert2 a eq copy_a;
    for key in keys do
        // elm[key] := ExpandFractionToGivenPowerByIndex(elm[key], r, [1..#elm[key]`Denominators - 1 - BoolToInt(x_in_lockey)]);
        // "------------------------------------";
        // key;
        // x_in_lockey;
        // elm[key]`Denominators;
        // GetDenominators(rr, key);
        // #elm[key]`Denominators - 2;
        elm[key] := ExpandFractionToGivenPowerByIndex(elm[key], GetDenominators(rr, key), [1..#key]);
    end for;
    assert2 a eq copy_a;

    // keys_i := SetToSequence(subsets(U,1));
    // keys_i := [[-i] : i in [1..#U[1]]] cat [[i] : i in [1..#U[2]]];
    // xir := [];
    xir_no_r := [];

    if AeqA0 then // Not elegant!
        keys_i := [[i] : i in [1..#U[2]]];
        xir_no_r := U[2];
        xir := [xir_no_r[i]^rr[2][i] : i in [1..#xir_no_r]];
        // for i in keys_i do
        //     if i[1] lt 0 then
        //         // Append(~xir, (get_denominator(U,i[1])*A.2)^r);
        //         Append(~xir_no_r, (get_denominator(U,i[1])*A.2));
        //     else
        //         // Append(~xir, get_denominator(U,i[1])^r);
        //         Append(~xir_no_r, get_denominator(U,i[1]));
        //     end if;
        // end for;
    else
        keys_i := [[-i] : i in [1..#U[1]]];
        xir_no_r := U[1];
        xir := [xir_no_r[i]^rr[1][i] : i in [1..#xir_no_r]];
        // for i in keys_i do
            // if i[1] gt 0 then
            //     // Append(~xir, (get_denominator(U,i[1])*A.2)^r);
            //     Append(~xir_no_r, (get_denominator(U,i[1])*A.2));
            // else
            //     // Append(~xir, get_denominator(U,i[1])^r);
            //     Append(~xir_no_r, get_denominator(U,i[1]));
            // end if;
        // end for;
    end if;

    // Old way...
    // m, lambda := power_coordinates_quotient_ring(P,I,[P!g : g in xir],P!f);
    // m, lambda := PowerCoordinatesQuotientRing(A, P, I, [g^r : g in xir_no_r], f);


    if UseGCD or IsFinite(BaseRing(P)) then
        lambda := CoverGCD(xir, 2*a`Parent`Curve`Power, A, P, I);
        m := 0; // Artifact, remove when time
    else
        m, lambda := PowerCoordinatesQuotientRing(A, P, I, xir, f);
    end if;


    // if AeqA0 then
    //     lambda := [A!0 : _ in [1..#U[1]]] cat lambda;
    // else
    //     lambda := lambda cat [A!0 : _ in [1..#U[2]]];
    // end if;
    // m, lambda := TradeoffPowerCoordinatesQuotientRing(A, P, I, xir_no_r, f, r);

    smaller_keys := subsets(U, Power(a)); // + 1 - 1
    belm := AssociativeArray();


    for s_key in smaller_keys do
        x_in_denoms := A.2 in GetDenominators(a, s_key);
        // bla;
        if x_in_denoms then
            assert3 GetDenominators(a, s_key)[#GetDenominators(a, s_key) - 1] eq A.2;
        end if;

        belmnum := A!0;
        max_f_pow := 0;
        max_x_pow := 0;
        for j in [1..#keys_i] do
            if not keys_i[j][1] in s_key then
                elm_not_sorted := elm_not_sorted_key(elm, keys_i[j] cat s_key, a`Parent`Type);
                max_f_pow := Maximum( max_f_pow, last_element(elm_not_sorted`Powers) );
                if x_in_denoms then
                    assert2 elm_not_sorted`Denominators[#elm_not_sorted`Denominators - 1] eq A.2;
                    max_x_pow := Maximum( max_x_pow, elm_not_sorted`Powers[#elm_not_sorted`Powers - 1]);
                end if;
            end if;
        end for;
        for j in [1..#keys_i] do
            if not keys_i[j][1] in s_key then
                elm_not_sorted := elm_not_sorted_key(elm, keys_i[j] cat s_key, a`Parent`Type);
                assert3 last_element(elm_not_sorted`Denominators) eq f or f eq 1; // TODO: This is bad!
                if x_in_denoms then
                    assert3 elm_not_sorted`Denominators[#elm_not_sorted`Powers - 1] eq A.2;
                end if;
                xpow := x_in_denoms select max_x_pow - elm_not_sorted`Powers[#elm_not_sorted`Powers - 1] else 0;
                belmnum +:= A!lambda[j]*elm_not_sorted`Numerator * f^(max_f_pow - last_element(elm_not_sorted`Powers))*A.2^xpow;
            end if;
        end for;
        assert3 last_element(GetDenominators(a,s_key)) eq f;
        // "----------------";
        // s_key;
        // x_in_lockey;
        xpow_seq := x_in_denoms select [max_x_pow] else [];
        // #GetDenominators(a,s_key);
        // #([GetDenominator(rr, s_key[i]) : i in [1..#GetDenominators(U,s_key) ]] cat xpow_seq cat [ max_f_pow + m]);
        belm[s_key] := FractionSetDenum(A, belmnum, GetDenominators(a,s_key), [GetDenominator(rr, s_key[i]) : i in [1..#GetDenominators(U,s_key) ]] cat xpow_seq cat [ max_f_pow + m] );
        // belm[s_key] := FractionSetDenum(A, belmnum, GetDenominators(a,s_key), [r : _ in [1..#GetDenominators(a,s_key) - 1]] cat [ max_f_pow + m] );
        if A.2 in belm[s_key]`Denominators then
            assert2 Position(belm[s_key]`Denominators, A.2) eq (#belm[s_key]`Denominators - 1);
            // belm[s_key]`Powers[ Position(belm[s_key]`Denominators, A.2) ] := r*#[ x : x in s_key | (x lt 0) eq AeqA0 ] + max_x_pow;
            belm[s_key]`Powers[ Position(belm[s_key]`Denominators, A.2) ] := max_x_pow;
        end if;
    end for;
    
    C := Copy(a`Parent);
    C`Power := Power(a) - 1;
    //b := CreateCChainElt(C, belm : checks := false); // checks = false, because U is "bad", and the element is not given over k(x)
    b := CreateCChainElt(C, belm : checks := false); // I think I do not want to remove double Denominators here

    assert a eq CDerivative(b);
    return b;
end intrinsic; 

// if f is a product, we can still call AntiderivativeAffine, and f is in the list if denominator...
// TODO: Careful: if f is the same as one of the elements of U, we get problems........... :( 
intrinsic AntiderivativeAffine(a::CChainElt, P::RngMPol, I::RngMPol, f::SeqEnum) -> CChainElt
    {}
    // &+Cover(a)[1] in [1,2];
    // aa := Copy(a : checks := false);
    aa := Copy(a);
    for key in Keys(aa`Element) do
        aa`Element[key] := ConsolidateDenominators(aa`Element[key], f); // TODO: I think this is stupid, and causes the powers to be higher...
        // On the other hand, easier to programm...
    end for;
    aa`Parent`Localisation := &*f;
    b := AntiderivativeAffine(aa, P, I, &*f);
    for key in Keys(b`Element) do
        denom := b`Element[key]`Denominators;
        assert2 denom[#denom] eq &*f;
        b`Element[key]`Denominators := [ denom[i] : i in [1..#denom - 1]] cat f;
        b`Element[key]`Powers := [ b`Element[key]`Powers[i] : i in [1..#denom - 1]] cat [b`Element[key]`Powers[#denom] : _ in [1..#f]];
    end for;
    assert2 a eq CDerivative(b);
    return b;
end intrinsic;

intrinsic ShiftCCEltA0(a::CChainElt : sort := true) -> CChainElt
    {}
    //anew := Copy(a : checks := false);
    anew := Copy(a);
    X := a`Parent`Curve;
    for key in Keys(anew`Element) do
        anew`Element[key] := ShiftFractionIntoA0(anew`Element[key], X);
    end for;
    anew`Parent`Cover := ShiftCoverIntoA0(anew`Parent`Cover, X);
    if not Type(a`Parent`Localisation) eq BoolElt then
        if Type(a`Parent`Localisation) eq SeqEnum then
            anew`Parent`Localisation := ShiftCoverIntoA0([* [], anew`Parent`Localisation *], X : checks := false)[2];
        else
            anew`Parent`Localisation := ShiftCoverIntoA0([* [], [anew`Parent`Localisation] *], X : checks := false)[2][1];
        end if;
    end if;
    if sort then
        SortCCElt(anew);
    end if;
    return anew;
end intrinsic;

intrinsic ShiftCCEltAinf(a::CChainElt : sort := true) -> CChainElt
    {}
    // anew := Copy(a : checks := false);
    anew := Copy(a);
    X := a`Parent`Curve;
    for key in Keys(anew`Element) do
        anew`Element[key] := ShiftFractionIntoAinf(anew`Element[key], X);
    end for;
    anew`Parent`Cover := ShiftCoverIntoAinf(anew`Parent`Cover, X);
    if not Type(a`Parent`Localisation) eq BoolElt then
        if Type(a`Parent`Localisation) eq SeqEnum then
            anew`Parent`Localisation := ShiftCoverIntoAinf([* anew`Parent`Localisation, [] *], X : checks := false)[1];
        else
            anew`Parent`Localisation := ShiftCoverIntoAinf([* [anew`Parent`Localisation], [] *], X : checks := false)[1][1];
        end if;
    end if;
    if sort then
        // "-----------------------------------------";
        // anew`Parent`Localisation;        
        // "......................................";
        // anew`Parent`LocalisationKey;
        // "::::::::::::::::::::::::::::::::::::::::::";        
        SortCCElt(anew);
    end if;
    return anew;
end intrinsic;



// The cover has to be given to this function, since a does not contains enough information...
intrinsic ShiftCCEltFromA0(a::CChainElt, U::List, Loc::SeqEnum) -> CChainElt
    {}
    //anew := Copy(a : checks := false);
    anew := Copy(a);
    for key in Keys(anew`Element) do
        anew`Element[key] := ShiftFractionFromA0(anew`Element[key], a`Parent`Curve);
    end for;
    anew`Parent`Cover := U;
    anew`Parent`Localisation := Loc;
    FixDenominators(anew);
    return anew;
end intrinsic;

// Same note...
intrinsic ShiftCCEltFromAinf(a::CChainElt, U::List, Loc::SeqEnum) -> CChainElt
    {}
    // anew := Copy(a : checks := false);
    anew := Copy(a);
    for key in Keys(anew`Element) do
        anew`Element[key] := ShiftFractionFromAinf(anew`Element[key], a`Parent`Curve);
    end for;
    anew`Parent`Cover := U;
    anew`Parent`Localisation := Loc;

    // Problem: The denominators now do not match up with U. We need to fix that...
    FixDenominators(anew); // For some reason, this does not work...
    return anew;
end intrinsic;

// There is a lot of copy and paste between this and BetterGluing. Can I unify this???
intrinsic AntiderivativeAffineKey(a::CChainElt, V::List, keyV::SeqEnum) -> CChainElt
    {}
    // &+Cover(a)[1] in [1,2];
    X := a`Parent`Curve;
    // first : do some surgary on a. 
    if Maximum(keyV) lt 0 then
        // if Vt not\subset U0, then we have to work over Ainf!!
        aa := ShiftCCEltAinf(a);
        denums := get_denominators(ShiftCoverIntoAinf(V, X), keyV);
        bb := AntiderivativeAffine(aa, X`Pinf, X`Iinf, denums);
        b := ShiftCCEltFromAinf(bb, a`Parent`Cover, GetDenominators(V, keyV));
        b`Parent`Cover := a`Parent`Cover;
    else
        aa := ShiftCCEltA0(a);
        denums := get_denominators(ShiftCoverIntoA0(V, X), keyV);
        bb := AntiderivativeAffine(aa, X`P0, X`I0, denums);
        b := ShiftCCEltFromA0(bb, a`Parent`Cover, GetDenominators(V, keyV));
        b`Parent`Cover := a`Parent`Cover;
    end if;

    // // TODO: THINK ABOUT THIS!
    for key in Keys(b`Element) do
        ReducePowers(b`Element[key], key, X);
    end for;
    return b;
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                    Gluing                                      //
//                                                                //
////////////////////////////////////////////////////////////////////

/*
Given a list L, and an integers 1 <= k <= #L, return the maximum of [L[i] : i ne k]
*/
function maximum_without_elemet(L,k)
    return Maximum([L[i] : i in [1..#L] | i ne k]);
end function;

/*
Input:
    - for now, I also require P,I such that A = P / I, but this should some day be stored in a....
    - c in A, such that OX(V) = A_c (V = D_U0(c))
        . I think I assume that c not in U, otherwise we would do something different...
        . This is not checked!
    - a in C''_0^0(U \cap V, O_X) (k > 0), stored as normal fractions, but c is also allowed as denominator
        . I tried: a in C''_0^0(U, O_X) (k > 0...), where $X$ is an AFFINE curve, where OX(X) is A_c, and a is made up from double fractions!!!!!!!!!!!!!!!!
        . I think this is to complicated...
Return
    - b in O_X(Uk) such that b|{U_i \cap U_k}  = a_i for every
Theory: Liu, 2.3.1
Note:
    - I think I have to give stuff in the polynomial ring, otherwise I cannot do Groebner Stuff....
    - The help polynomials are smaller if y > x
*/

intrinsic GluingPrincial(a::CChainElt, P::Rng, I::., f::RngElt) -> FractionElt // TODO: better types....
    {}
    require Power(a) eq 0 : "The power has to be 0";
    require IsCBoundary(a) : "a has to be a Boundary";
    A := P / I;
    U := Cover(a);

    elm := a`Element;
    keys := SetToSequence( subsets(U, 1) );
    assert3 keys eq SetToSequence(Keys(elm) );

    // // NEW:::::::::::::::::::::::::::
    // AeqA0 := CompareRings(A, a`Parent`Curve`A0);
    // for key in keys do
    //     elm[key] := ExpandDenominators(elm[key], GetDenominators(a, key : useloc := true));
    // end for;
    // rr := [* [0 : _ in [1..#U[1]]], [0 : _ in [1..#U[2]]] *];
    // for key in keys do // This should be done cleaner, since every key appears exactly once!
    //     for i in [1..#key] do
    //         // assert3 elm[key]`Denominators[i] eq GetDenominator(U, key[i]);
    //         pow := elm[key]`Powers;
    //         if key[i] lt 0 then
    //             rr[1][-key[i]] := Maximum(rr[1][-key[i]], pow[i]);
    //         else
    //             rr[2][key[i]] := Maximum(rr[2][key[i]], pow[i]);
    //         end if;
    //     end for;
    // end for;
    // if AeqA0 then
    //     tau := 1;
    //     xir_no_r := U[2];
    //     xir := [xir_no_r[i]^rr[2][i] : i in [1..#xir_no_r]];
    // else
    //     tau := -1;
    //     xir_no_r := U[1];
    //     xir := [xir_no_r[i]^rr[1][i] : i in [1..#xir_no_r]];
    // end if;
    // m, lambda := PowerCoordinatesQuotientRing(A, P, I, xir, f);
    // // lambda := CoverGCD(xir, 2*a`Parent`Curve`Power, A, P, I);
    // // m := 0; // Artifact, remove when time
    // bb := [];
    // for i in [1..#lambda] do
    //     assert3 elm[[tau*i]]`Denominators[1] eq GetDenominator(U, tau*i);
    //     denoms := RemoveEntry(elm[[tau*i]]`Denominators, 1);
    //     pow := RemoveEntry(elm[[tau*i]]`Powers, 1);
    //     pow := [ p + m : p in pow];
    //     Append( ~bb, FractionSetDenum(A, A!lambda[i]*elm[[tau*i]]`Numerator, denoms, pow));
    //     // denoms, pow := SelectNonMembership(elm[keys[i]]`Denominators, GetDenominators(U, keys[i]), elm[keys[i]]`Powers);
    //     // assert &*denoms eq f; ???
    //     // pow := [ p + m : p in pow];
    //     // Append(~bb,FractionSetDenum( A, A!lambda[i]*elm[keys[i]]`Numerator, denoms, pow ));
    // end for;

    NEWTRY := true;

    if NEWTRY then
        xir_no_r := [ get_total_denominator_cover(U,key) : key in keys ];
        xir := [ get_total_denominator_cover(U,key)^IntMaximum(SelectByMembership( elm[key]`Denominators, get_denominators(U, key), elm[key]`Powers)) : key in keys ];
        lambda := CoverGCD(xir, 2*a`Parent`Curve`Power, A, P, I);
        m := 0;
    else
        // OLD:::::::::::::::::::::::::::::::::::::::::::::::::::::::::::::::::::::::::

        // r := Maximum( [ IntMaximum( elm[key]`Powers ) : key in keys ] );
        r := Maximum( [ IntMaximum( SelectByMembership( elm[key]`Denominators, get_denominators(U, key), elm[key]`Powers) ) : key in keys ] );
        for key in keys do
            elm[key] := ExpandDenominators(elm[key], GetDenominators(U,key));
            elm[key] := ExpandFractionToGivenPower(elm[key], r, get_denominators(U, key));
            // I need full Denominators...
        end for;

        xir_no_r := [ get_total_denominator_cover(U,key) : key in keys ];

        if UseGCD or IsFinite(BaseRing(P)) then
            xir := [g^r : g in xir_no_r];
            lambda := CoverGCD(xir, 2*a`Parent`Curve`Power, A, P, I);
            m := 0; // Artifact, remove when time
        else
            m, lambda := PowerCoordinatesQuotientRing(A, P, I, [g^r : g in xir_no_r],f);
        end if;
    end if;
    bb := [];
    for i in [1..#lambda] do
        denoms, pow := SelectNonMembership(elm[keys[i]]`Denominators, GetDenominators(U, keys[i]), elm[keys[i]]`Powers);
        // assert &*denoms eq f;
        pow := [ p + m : p in pow];
        Append(~bb,FractionSetDenum( A, A!lambda[i]*elm[keys[i]]`Numerator, denoms, pow ));
    end for;

    // BOTH::::::::::::::::::::::::::::::::::::::::::::::::::::::::::::::

    b := &+bb;
    for key in keys do
        assert b eq elm[key];
    end for;
    return b;
end intrinsic;

/*
Given
    - V an open cover of X
    - keyV, indicating an open subset Vt of X
    - a in C_0^0(U \cap Vt, OX)
        . everything here is given over k(x)...
Calculate
    - b in OX(Vt), the gluing of a
        . again everything here given over k(x)
Notes:
    - Most of the work is already being done in GluingPrincipal, we just have to ensure the data types are correct!!!
*/
/*
Test:
X := CreateEllipticCurveOverP1(Rationals(),1,1);
kx<x> := BaseRing(X`A0inf);
A0inf<y> := X`A0inf;
c1 := (1+y); c2 := (1-y); U := [* [A0inf!1], [c1,c2] *];
d1 := x*c1; d2 := x*c2; d3 := x + 1; V := [* [A0inf!1], [d1,d2,d3] *];
keyV := [1,3]; c := d1*d3;
C := New(CechChain); C`Cover := U; C`Curve := Copy(X); C`Power := 0; C`Type := "add"; C`Localisation := [c];
// The element thas is being glued:
bnn := x^2 - 2*y + 1;
b := FractionSetDenum(A0inf, A0inf!bnn, [c], [2]);
elm := AssociativeArray();
elm[[-1]] := FractionSetDenum(A0inf, bnn*c, [c], [3]);
elm[[1]] := FractionSetDenum(A0inf, (bnn*(c1)^3), [c,c1], [2,3]);
elm[[2]] := FractionSetDenum(A0inf, (bnn*(c2)^1), [c,c2], [2,1]);
b eq elm[[-1]]; b eq elm[[1]]; b eq elm[[2]];
a := CreateCChainElt(C, elm);
bg := BetterGluing(a, V, keyV);
bg eq b;
// Now gluing over Uinf:
c1 := (1+y/x^2); c2 := (1-y/x^2); U := [* [c1,c2], [A0inf!1] *];
bnn := 1/x^3 - 2*y/x^2 + 1; // Note: this has to be given over k[1/x,y/x^2]
keyV := [-1]; c := 1;
b := FractionSetDenum(A0inf, A0inf!bnn, [c], [2]);
C := New(CechChain); C`Cover := U; C`Curve := Copy(X); C`Power := 0; C`Type := "add"; C`Localisation := [A0inf!1];
elm := AssociativeArray();
elm[[1]] := FractionSetDenum(A0inf, bnn*c, [c], [3]);
elm[[-1]] := FractionSetDenum(A0inf, (bnn*(c1)^3), [c,c1], [2,3]);
elm[[-2]] := FractionSetDenum(A0inf, (bnn*(c2)^1), [c,c2], [2,1]);
b eq elm[[1]]; b eq elm[[-1]]; b eq elm[[-2]];
a := CreateCChainElt(C, elm);
bg := BetterGluing(a, V, keyV);
bg eq b;
*/
intrinsic BetterGluing(a::CChainElt, V::List, keyV::SeqEnum) -> FractionElt
    {}
    X := a`Parent`Curve;
    // keyV;
    if Maximum(keyV) lt 0 then
        // if Vt not\subset U0, then we have to work over Ainf!!
        aglue := ShiftCCEltAinf(a);

        denums := get_denominators(ShiftCoverIntoAinf(V, X`Ainf, X`Pinf, X`P0inf, X`A0inf), keyV);
        denum := get_total_denominator_cover(ShiftCoverIntoAinf(V, X`Ainf, X`Pinf, X`P0inf, X`A0inf), keyV);
        assert3 denum eq &*denums;

        bglue := GluingPrincial(aglue, X`Pinf, X`Iinf, denum);
        // assert #bglue`Denominators eq 1;
        // bglue`Denominators := denums;
        // bglue`Powers := [bglue`Powers[1] : _ in [1..#denums]];

        b := ShiftFractionFromAinf(bglue, X`Pinf, X`A0inf, X`P0inf);
    else
        aglue := ShiftCCEltA0(a);

        denums := get_denominators(ShiftCoverIntoA0(V, X`A0, X`P0, X`P0inf), keyV);
        denum := get_total_denominator_cover(ShiftCoverIntoA0(V, X`A0, X`P0, X`P0inf), keyV);
        assert3 denum eq &*denums;
        if Minimum(keyV) lt 0 then
            // "HI";
            denum *:= Parent(denum).2;
            Append(~denums, Parent(denum).2);
        end if;

        bglue := GluingPrincial(aglue, X`P0, X`I0, denum);

        //assert #bglue`Denominators eq 1;
        //bglue`Denominators := denums;
        //bglue`Powers := [bglue`Powers[1] : _ in [1..#denums]];
        b := ShiftFractionFromA0(bglue, X`P0, X`A0inf, X`P0inf);
    end if;
    
    // // TODO: THINK ABOUT THIS!
    ReducePowers(b, keyV, X);
    return b;
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                    Passing to a refinement                     //
//                                                                //
////////////////////////////////////////////////////////////////////

/*
given a cover U, and an element c, find the position of c in U[1] or U[2]...
*/
function find_position_in_cover(U,c)
    assert not (c in U[1] and c in U[2]);
    return -Position(U[1],c) + Position(U[2],c);
end function;

/*
given a key, and a refinement map sigma, return the refined key (or unrefined key???)
*/
function refined_key(key,sigma)
    L := [ get_denominator(sigma, k)[1] : k in key ];
    if #L eq #Set(L) then
        SL, tau := SortSignum(L);
        return true, L, SL, tau;
    else
        return false, [], [], 1;
    end if;
end function;

/*
given a fraction f, and two covers U,V, and a refinement map sigma, shift f from U to V...

Probably can take the asserts out!
*/
function refine_fraction(f, U, V, sigma, bkey, unsorted_akey, akey);
    g := Copy(f);
    for i in [1..#f`Denominators] do
        den := f`Denominators[i];
        // pos_a := find_position_in_cover(U,den);
        pos_a := akey[Position(GetDenominators(U, akey), den)];
        assert3 get_denominator(U, pos_a) eq den;
        pos := Position(unsorted_akey, pos_a);
        if pos ne 0 then
            assert3 get_denominator(sigma, bkey[pos])[1] eq pos_a;
            sig := get_denominator(sigma, bkey[pos]);
            assert3 sig[1] eq pos_a;
            assert3 get_denominator( V, bkey[pos]) eq sig[2]*den;
            g`Denominators[i] := get_denominator( V, bkey[pos]);
            g`Numerator := g`Numerator * sig[2]^g`Powers[i];
            if InverseStored(f) then
                g`InvNumerator := g`InvNumerator * sig[2]^g`InvPowers[i];
                assert3 TestInverse(g);
            end if;
        else
            // unsorted_akey; pos_a;
            error "This should not be reached!";
        end if;
    end for;
    assert3 f eq g;
    return g;
end function;


/*
Given
    - a in C^p(U,OX)
    - V a refinement of U
    - sigma a refinement-map, as defined elsewhere
return
    - the corresponding b in C^p(V,OX)
*/
intrinsic PassingToRefinement(a::CChainElt, V::List, sigma::List) -> CChainElt
    {}
    aelm := copy_ass_arr(a`Element);
    p := Power(a);
    belm := AssociativeArray();

    keys := subsets(V, p + 1);
    for key in keys do
        unique, unsorted_akey, akey, sng := refined_key(key, sigma);
        if unique then
            belm[key] := refine_fraction(aelm[akey], Cover(a), V, sigma, key, unsorted_akey, akey);
            if sng eq -1 then
                belm[key] := InverseFraction(a`Parent`Type, belm[key]);
            end if;
        else
            belm[key] := UnitFraction( a`Parent`Type, a`Parent`Curve`A0inf);
        end if;
    end for;
    CV := Copy(a`Parent);
    CV`Cover := V;
    b := CreateCChainElt(CV, belm);
    return b;
end intrinsic;

intrinsic PassingToRefinement(a::CChainElt, C, sigma::List : KeepStandard := false) -> CChainElt
    {}
    b := PassingToRefinement(a, C`Cover, sigma);
    assert2 b`Parent eq C;
    b`Parent := C;
    if KeepStandard then
        b`StandardRep := [* a, UnitChain(ChangeP(C, -1)) *];
    end if;;
    return b;
end intrinsic;


///////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////





declare type DCechChain[DCChainElt];

declare attributes DCechChain:
    CoverU, CoverV, Curve, PowerU, PowerV; // We do not use Type here, since it only makes sense to consider them for additive

declare attributes DCChainElt:
    Parent, Element;

////////////////////////////////////////////////////////////////////
//                                                                //
//                        Helper Functions                        //
//                                                                //
////////////////////////////////////////////////////////////////////

function keys_double_cover(U, V, p, q)
    return subsets(U,p), subsets(V,q);
end function;

function full_keys_double_cover(U,V,p,q)
    return { [keyU,keyV] : keyU in subsets(U,p), keyV in subsets(V,q) };
end function;

intrinsic CheckCompleteness(a::DCChainElt) -> BoolElt
    {}
    return Keys(a`Element) eq full_keys_double_cover(Parent(a)`CoverU,Parent(a)`CoverV, Parent(a)`PowerU + 1, Parent(a)`PowerV + 1);
end intrinsic;

intrinsic CheckCC(C::DCechChain) -> BoolElt
    {}
    tb := GetTraceback();
    SetTraceback(false);
    try
        ret := CheckCurve(C`Curve);
        ret and:= CheckCover(C`Curve,C`CoverU);
        ret and:= CheckCover(C`Curve,C`CoverV);
        ret and:= (C`PowerU in Integers()) and (C`PowerU ge 0);
        ret and:= (C`PowerV in Integers()) and (C`PowerV ge 0);
        SetTraceback(tb);
        return ret;
    catch e
        SetTraceback(tb);
        return false;
    end try;
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                        Creation and Copy                       //
//                                                                //
////////////////////////////////////////////////////////////////////

intrinsic Copy(C::DCechChain) -> DCechChain
    {}
    D := New(DCechChain);
    D`CoverU := C`CoverU;
    D`CoverV := C`CoverV;
    D`Curve := C`Curve;
    D`PowerU := C`PowerU;
    D`PowerV := C`PowerV;
    return D;
end intrinsic;

intrinsic CreateCChainElt(C::DCechChain, E::Assoc) -> DCChainElt
    {}
    a := New(DCChainElt);
    a`Parent := Copy(C);
    a`Element := copy_ass_arr(E);
    require CheckCC(C) : "C is wrong";
    require CheckCompleteness(a) : "The element given is incomplete";
    // for key in Keys(a`Element) do
    //     ReducePowers(a`Element[key]);
    // end for;
    return a;
end intrinsic;

// Do I also have to copy the element???? YES!!!
intrinsic Copy(a::DCChainElt) -> DCChainElt
    {}
    return CreateCChainElt(a`Parent, copy_ass_arr(a`Element));
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                    Comparing                                   //
//                                                                //
////////////////////////////////////////////////////////////////////

intrinsic 'eq' (C::DCechChain, D::DCechChain) -> BoolElt
    {}
    return (C`CoverU eq D`CoverU) and (C`CoverV eq D`CoverV) and (C`Curve eq D`Curve) and (C`PowerU eq D`PowerU) and (C`PowerU eq D`PowerU);
end intrinsic;

intrinsic 'eq' (a::DCChainElt, b::DCChainElt) -> BoolElt
    {}
    ret := a`Parent eq b`Parent;
    if ret then
        ret := ret and Keys(a`Element) eq Keys(b`Element);
        if ret then
            for key in Keys(a`Element) do
                ret := ret and (a`Element[key] eq b`Element[key]);
            end for;
        end if;
    end if;
    return ret;
end intrinsic

////////////////////////////////////////////////////////////////////
//                                                                //
//                           Printing and parents...              //
//                                                                //
////////////////////////////////////////////////////////////////////

intrinsic Print(C::DCechChain)
    {}
    printf "C^{p,q}(U,V,O_X): X: %o, p: %o, q: %o,\nU: %o\nV: %o", C`Curve, C`PowerU, C`PowerV, StringCover(C`CoverU), StringCover(C`CoverV);
end intrinsic;

function key_to_stg(key)
    return "[" cat ListToSting(key[1] : short := true) cat "," cat ListToSting(key[2] : short := true) cat "]";
end function;

// maybe nicer with levels, but I do not understand them...
intrinsic ShortPrint(a::DCChainElt)
    {}
    printf CCToStg(a);
end intrinsic;

intrinsic Print(a::DCChainElt)
    {}
    Print(a`Parent);
    ShortPrint(a);
end intrinsic;

intrinsic FullPrint(a::DCChainElt)
    {}
    for key in Keys(a`Element) do
        printf "\nPos: %o, " cat ShortStgForCech(a`Element[key], get_denominators(a`Parent`CoverU, key[1]) cat get_denominators(a`Parent`CoverV, key[2]), "add" : full := true), key_to_stg(key);
    end for;
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                    Adding                                      //
//                                                                //
////////////////////////////////////////////////////////////////////

/*
Test (probably overkill...)
X := CreateEllipticCurveOverP1(Rationals(),1,1);
kx<x> := BaseRing(X`A0inf);
A0inf<y> := X`A0inf;

b1 := (1 + y/x^2 + 1/x); b2 := (1 - y/x^2 - 1/x); c1 := (1+y); c2 := (1-y); V := [* [b1,b2],[c1,c2] *];
a1 := (1 + y^2/x^4 + 1/x^3); a2 := 1 - y^2/x^4 - 1/x^3; d1 := x*c1; d2 := x*c2; d3 := x + 1; U := [* [a1,a2], [d1,d2,d3] *];
C := New(CechChain); C`Cover := V; C`Curve := Copy(X); C`Power := 1; C`Type := "add";
elm := AssociativeArray();
elm[[-2,-1]] := FractionSetDenum(A0inf, y / x^2, [b1,b2], [0,1]);
elm[[-2,1]] := FractionSetDenum(A0inf, y/x^2 + y/x + y + x, [b2,c1], [1,1]);
elm[[-2,2]] := FractionSetDenum(A0inf, 2*y-x, [b2,c2], [2,2]);
elm[[-1,1]] := FractionSetDenum(A0inf, 2*y/x-x, [b1,c1], [1,3]);
elm[[-1,2]] := FractionSetDenum(A0inf, 2*y*x^2-x, [b1,c2], [2,1]);
elm[[1,2]] := FractionSetDenum(A0inf, 2*y-x^2, [c1,c2], [1,2]);
a := CreateCChainElt(C,elm);
CheckCompleteness(a);

aa := IsoCToCII(a, U);
bb := UnitChain(aa);
aa + bb eq bb + aa;
*/
intrinsic '+'(a::DCChainElt, b::DCChainElt)-> DCChainElt
    {}
    require a`Parent eq b`Parent : "Parent do not match";
    keys := Keys(a`Element);
    celm := AssociativeArray();
    for key in keys do
        celm[key] := a`Element[key] + b`Element[key];
    end for;
    c := CreateCChainElt(a`Parent, celm);
    return c;
end intrinsic;

intrinsic '-' (a::DCChainElt) -> DCChainFullElt
    {}
    b := Copy(a);
    for key in Keys(b`Element) do
        b`Element[key] := -b`Element[key];
    end for;
    return Copy(b); // I return a copy to get the tests in...
end intrinsic;

intrinsic '-' (a::DCChainElt, b::DCChainFullElt) -> DCChainFullElt
    {}
    return a + -b;
end intrinsic;


////////////////////////////////////////////////////////////////////
//                                                                //
//                        Attributes etc.                         //
//                                                                //
////////////////////////////////////////////////////////////////////

intrinsic Parent(a::DCChainElt) -> DCechChain
    {}
    return Copy(a`Parent);
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                    Unit Chain                                  //
//                                                                //
////////////////////////////////////////////////////////////////////

// given DCechChain, create the corresponsing unit chain
intrinsic UnitChain(C::DCechChain) -> DCChainElt
    {}
    elm := AssociativeArray();
    for keyU in subsets(C`CoverU, C`PowerU + 1), keyV in subsets(C`CoverV, C`PowerV + 1) do
        elm[[keyU,keyV]] := UnitFraction("add", RingOfFractionsSetDenom(C`Curve`A0inf));
    end for;
    a := CreateCChainElt(C,elm); // There should be 'Copy' in there, therefore I do not need one here!
    return a;
end intrinsic;

intrinsic UnitChain(a::DCChainElt) -> CChainElt
    {}
    return UnitChain(Parent(a));
end intrinsic;

intrinsic IsUnitChain(a::DCChainElt) -> BoolElt
    {}
    return a eq UnitChain(a);
end intrinsic;



////////////////////////////////////////////////////////////////////
//                                                                //
//                        Derivative Double Compelx               //
//                                                                //
////////////////////////////////////////////////////////////////////

/*
For a in C^p,q(U,OX) or OX*, calculate d'a
*/
intrinsic DCDerivativeI(a::DCChainElt) -> DCChainElt
    {}
    C := a`Parent;
    U := C`CoverU;
    V := C`CoverV;

    // Cnew := C; // Apparently, this is bad
    Cnew := Copy(C);
    Cnew`PowerU := C`PowerU + 1;

    delm := AssociativeArray();
    keysU, keysV := keys_double_cover(U,V,Cnew`PowerU + 1, Cnew`PowerV + 1);
    for keyV in keysV do
        for keyU in keysU do
            delm_key := UnitFraction("add", C`Curve`A0inf);
            tau := 1;
            // for keyU = (k1,...,kn), (da)_key is defined as sum_{i=1}^n (-1)^i a_(k1,...,hat(ki),...,kn)|U_key (additively written)
            for k in keyU do
                // k is the one we omit here..
                smaller_key := [ kk : kk in keyU | kk ne k ]; // this is (k1,...,hat(ki),...,kn)
                // get a_(k1,...,hat(ki),...,kn)
                if tau eq 1 then
                    delm_key := CombineFractions("add",delm_key,a`Element[[smaller_key,keyV]]);
                else
                    delm_key := CombineFractions("add",delm_key, InverseFraction("add",a`Element[[smaller_key,keyV]]));
                end if;
                tau := -1*tau;
            end for;
            delm[[keyU,keyV]] := delm_key;
        end for;
    end for;
    // da := rec< chains | cover := U, curve := a`curve, power := a`power + 1, type := type, element := delm >;
    da := CreateCChainElt(Cnew, delm);
    // assert CheckCompleteness(da); // TODO: Do this for double chains....
    //if type eq "mult" then
    //    assert check_inverse(da);
    // end if;
    return da;
end intrinsic;

intrinsic IsCBoundaryI(a::DCChainElt) -> Bool
    {}
    da := DCDerivativeI(a);
    return da eq UnitChain(da);
end intrinsic;

/*
For a in C^p,q(U,OX) or OX*, calculate d''a
*/
intrinsic DCDerivativeII(a::DCChainElt) -> DCChainElt
    // TODO Via SwitchUAndV and DCDerivativeI? Take care to get the right sign!!!
    {}
    C := a`Parent;
    U := C`CoverU;
    V := C`CoverV;

    // Cnew := C; // Apparently, this is bad
    Cnew := Copy(C);
    Cnew`PowerV := C`PowerV + 1;

    delm := AssociativeArray();
    keysU, keysV := keys_double_cover(U,V,Cnew`PowerU + 1, Cnew`PowerV + 1);
    for keyU in keysU do
        for keyV in keysV do
            delm_key := UnitFraction("add", C`Curve`A0inf);
            tau := (-1)^C`PowerU;
            // for keyU = (k1,...,kn), (da)_key is defined as sum_{i=1}^n (-1)^i a_(k1,...,hat(ki),...,kn)|U_key (additively written)
            for k in keyV do
                // k is the one we omit here..
                smaller_key := [ kk : kk in keyV | kk ne k ]; // this is (k1,...,hat(ki),...,kn)
                // get a_(k1,...,hat(ki),...,kn)
                if tau eq 1 then
                    delm_key := CombineFractions("add",delm_key,a`Element[[keyU, smaller_key]]);
                else
                    delm_key := CombineFractions("add",delm_key, InverseFraction("add",a`Element[[keyU, smaller_key]]));
                end if;
                tau := -1*tau;
            end for;
            delm[[keyU,keyV]] := delm_key;
        end for;
    end for;
    // da := rec< chains | cover := U, curve := a`curve, power := a`power + 1, type := type, element := delm >;
    da := CreateCChainElt(Cnew, delm);
    // assert CheckCompleteness(da); // TODO: Do this for double chains....
    //if type eq "mult" then
    //    assert check_inverse(da);
    // end if;
    return da;
end intrinsic;

intrinsic IsCBoundaryII(a::DCChainElt) -> Bool
    {}
    da := DCDerivativeII(a);
    return da eq UnitChain(da);
end intrinsic;

/*
given:
    - a in C^q(V,OX)
    - a second cover U
calculate:
    - the corresponding b in C_II^q(U,V,OX)
*/
intrinsic IsoCToCII(a::CChainElt, U::List) -> DCChainElt
    {}
    V := Cover(a);
    C := Parent(a);
    D := New(DCechChain);
    D`PowerU := 0;
    D`PowerV := C`Power;
    D`Curve := C`Curve;
    D`CoverU := U;
    D`CoverV := V;

    belm := AssociativeArray();
    for keyU in subsets(U,1), keyV in subsets(V, C`Power + 1) do
        belm[[keyU,keyV]] := Copy(a`Element[keyV]);
    end for;

    b := CreateCChainElt(D, belm);
    dsb := DCDerivativeI(b);
    assert2 dsb eq UnitChain(dsb);

    return b;
end intrinsic;

intrinsic ShiftDCCEltIntoU(a::DCChainElt, keyV::SeqEnum) -> CChainElt
    {}
    C := Parent(a);
    U := C`CoverU;

    CU := New(CechChain);
    CU`Power := C`PowerU;
    CU`Cover := U;
    CU`Type := "add";
    CU`Curve := C`Curve;
    CU`Localisation := GetDenominators(C`CoverV, keyV);
    CU`LocalisationKey := keyV;

    atelm :=  AssociativeArray();
    for keyU in subsets(U, CU`Power + 1) do
        atelm[keyU] := a`Element[[keyU, keyV]];
    end for;
    at := CreateCChainElt( CU, atelm );
    return at;
end intrinsic;

/*
given:
    - a in C_II^q(U,V,OX)
return
    - the corresponding b in C^q(V,OX)
Test for both:
X := CreateEllipticCurveOverP1(Rationals(),1,1);
kx<x> := BaseRing(X`A0inf);
A0inf<y> := X`A0inf;
c1 := (1+y); c2 := (1-y); U := [* [A0inf!1], [c1,c2] *];
d1 := x*c1; d2 := x*c2; d3 := x + 1; V := [* [A0inf!1], [d1,d2,d3] *];
C := New(CechChain); C`Cover := V; C`Curve := Copy(X); C`Power := 2; C`Type := "add"; C`Localisation := false;

a := UnitChain(C);
aa := IsoCToCII(a, U);
aaa := IsoCIIToC(aa);
a eq aaa;
// Now a more interesting example:
b1 := (1 + y/x^2 + 1/x); b2 := (1 - y/x^2 - 1/x); c1 := (1+y); c2 := (1-y); U := [* [b1,b2],[c1,c2] *];
d1 := x*c1; d2 := x*c2; d3 := x + 1; V := [* [A0inf!1], [d1,d2,d3] *];
C := New(CechChain); C`Cover := V; C`Curve := Copy(X); C`Power := 0; C`Type := "add"; C`Localisation := false;
elm := AssociativeArray();
elm[[-1]] := FractionSetDenum(A0inf, y / x^2, [], []);
elm[[1]] := FractionSetDenum(A0inf, x*y + y, [d1], [1]);
elm[[2]] := FractionSetDenum(A0inf, 2*y-x, [d2], [2]);
elm[[3]] := FractionSetDenum(A0inf, 2*y*x-x^2, [d3], [3]);
a := CreateCChainElt(C,elm);
aa := IsoCToCII(a, U);
aaa := IsoCIIToC(aa);
a eq aaa;
// One more:
b1 := (1 + y/x^2 + 1/x); b2 := (1 - y/x^2 - 1/x); c1 := (1+y); c2 := (1-y); V := [* [b1,b2],[c1,c2] *];
a1 := (1 + y^2/x^4 + 1/x^3); a2 := 1 - y^2/x^4 - 1/x^3; d1 := x*c1; d2 := x*c2; d3 := x + 1; U := [* [a1,a2], [d1,d2,d3] *];
C := New(CechChain); C`Cover := V; C`Curve := Copy(X); C`Power := 1; C`Type := "add"; C`Localisation := false;
elm := AssociativeArray();
elm[[-2,-1]] := FractionSetDenum(A0inf, y / x^2, [b1,b2], [0,1]);
elm[[-2,1]] := FractionSetDenum(A0inf, y/x^2 + y/x + y + x, [b2,c1], [1,1]);
elm[[-2,2]] := FractionSetDenum(A0inf, 2*y-x, [b2,c2], [2,2]);
elm[[-1,1]] := FractionSetDenum(A0inf, 2*y/x-x, [b1,c1], [1,3]);
elm[[-1,2]] := FractionSetDenum(A0inf, 2*y*x^2-x, [b1,c2], [2,1]);
elm[[1,2]] := FractionSetDenum(A0inf, 2*y-x^2, [c1,c2], [1,2]);
a := CreateCChainElt(C,elm);
aa := IsoCToCII(a, U);
aaa := IsoCIIToC(aa); // This takes some time...
a eq aaa;
*/
intrinsic IsoCIIToC(a::DCChainElt) -> CChainElt
    {}
    C := a`Parent;
    require C`PowerU eq 0 : "a has to be in C_II (p is not 0)";
    dsa := DCDerivativeI(a);
    require dsa eq UnitChain(dsa) : "a has to be in C_II (d'a = 0)";
    U := C`CoverU;
    V := C`CoverV;

    CU := New(CechChain);
    CU`Power := 0;
    CU`Cover := U;
    CU`Type := "add";
    CU`Curve := C`Curve;
    CU`Localisation := false;

    aelm := a`Element;
    belm := AssociativeArray();

    for t in subsets(V, C`PowerV + 1) do
//        atelm :=  AssociativeArray();
//        for keyU in subsets(U, 1) do
//            atelm[keyU] := aelm[[keyU, t]];
//        end for;
//        at := CreateCChainElt( CU, atelm );
        at := ShiftDCCEltIntoU(a, t);
        belm[t] := BetterGluing(at, V, t);
    end for;


    Cb := New(CechChain);
    Cb`Power := C`PowerV;
    Cb`Curve := C`Curve;
    Cb`Type := "add";
    Cb`Cover := V;
    Cb`Localisation := false;

    b := CreateCChainElt( Cb, belm : checks := false);
    FixDenominators(b);

    return Copy(b); // Copy for the checks...
end intrinsic;

intrinsic IsoCIToC(a::DCChainElt) -> CChainElt
    {}
    return IsoCIIToC(SwitchUAndV(a));
end intrinsic;


////////////////////////////////////////////////////////////////////
//                                                                //
//                        Switching U and V                       //
//                                                                //
////////////////////////////////////////////////////////////////////

intrinsic SwitchUAndV(C::DCechChain) -> DCechChain
    {}
    D := New(DCechChain);
    D`Curve := C`Curve;
    D`CoverU := C`CoverV;
    D`PowerU := C`PowerV;
    D`CoverV := C`CoverU;
    D`PowerV := C`PowerU;
    return D;
end intrinsic;

intrinsic SwitchUAndV(a::DCChainElt) -> DCChainElt
    {} 
    elm := AssociativeArray();
    for key in Keys(a`Element) do
        elm[[key[2],key[1]]] := a`Element[key];
    end for;
    b := CreateCChainElt(SwitchUAndV(a`Parent), elm);
    return b;
end intrinsic;

intrinsic IsoCToCI(a::CChainElt, U::List) -> DCChainElt
    {}
    return SwitchUAndV(IsoCToCII(a, U));
end intrinsic;


////////////////////////////////////////////////////////////////////
//                                                                //
//                    Gluing Antiderivatives                      //
//                                                                //
////////////////////////////////////////////////////////////////////

/*
given:
    - a in C^{p,q}_0'(U,V,OX)
        . p >= 1
return:
    - b in C^{p-1,q}(U,V,OX) such that d'b = a
TODO:
    - if U (or V?) is the standard cover, I can use the easier antiderivatives. Implement that!
Test:
X := CreateEllipticCurveOverP1(Rationals(),1,1);
kx<x> := BaseRing(X`A0inf);
A0inf<y> := X`A0inf;
// b1 := (1 + y/x^2 + 1/x); b2 := (1 - y/x^2 - 1/x); c1 := (1+y); c2 := (1-y); U := [* [b1,b2],[c1,c2] *];
// d1 := x*c1; d2 := x*c2; d3 := x + 1; V := [* [A0inf!1], [d1,d2,d3] *];
b1 := (1 + y/x^2 + 1/x); b2 := (1 - y/x^2 - 1/x); c1 := (1+y); c2 := (1-y); U := [* [b1,b2],[c1,c2] *];
a1 := (1 + y^2/x^4 + 1/x^3); a2 := 1 - y^2/x^4 - 1/x^3; d1 := x*c1; d2 := x*c2; d3 := x + 1; V := [* [a1,a2], [d1,d2,d3] *];
C := New(DCechChain); C`CoverU := U; C`CoverV := V; C`Curve := Copy(X); C`PowerU := 0; C`PowerV := 0;
elm := AssociativeArray();
elm[[[-2],[-2]]] := FractionSetDenum(A0inf, y / x^2 + 1 / x, [b2,a2], [1,2]);
elm[[[-2],[-1]]] := FractionSetDenum(A0inf, y / x^2 + 1, [b2,a1], [1,2]);
elm[[[-2],[1]]] := FractionSetDenum(A0inf, y / x^2 + y, [b2,d1], [1,3]);
elm[[[-2],[2]]] := FractionSetDenum(A0inf, y / x, [b2,d2], [1,1]);
elm[[[-2],[3]]] := FractionSetDenum(A0inf, x^2, [b2,d3], [2,2]);

elm[[[-1],[-2]]] := FractionSetDenum(A0inf, y / x^2 + 2 / x, [b1,a2], [2,1]);
elm[[[-1],[-1]]] := FractionSetDenum(A0inf, y / x^2 + 1 / x, [b1,a1], [1,2]);
elm[[[-1],[1]]] := FractionSetDenum(A0inf, y / x^2 + y / x + y, [b1,d1], [1,2]);
elm[[[-1],[2]]] := FractionSetDenum(A0inf, y / x + y, [b1,d2], [1,2]);
elm[[[-1],[3]]] := FractionSetDenum(A0inf, x^2 - 1, [b1,d3], [1,2]);

elm[[[1],[-2]]] := FractionSetDenum(A0inf, y / x^2 + 2 / x + x, [c1,a2], [1,1]);
elm[[[1],[-1]]] := FractionSetDenum(A0inf, y / x + x, [c1,a1], [1,1]);
elm[[[1],[1]]] := FractionSetDenum(A0inf, y + x*y , [c1,d1], [1,2]);
elm[[[1],[2]]] := FractionSetDenum(A0inf, y*2*x + y, [c1,d2], [1,1]);
elm[[[1],[3]]] := FractionSetDenum(A0inf, x^2 - 1, [c1,d3], [1,2]);

elm[[[2],[-2]]] := FractionSetDenum(A0inf, y / x^2 + y + x, [c2,a2], [1,1]);
elm[[[2],[-1]]] := FractionSetDenum(A0inf, y / x, [c2,a1], [1,1]);
elm[[[2],[1]]] := FractionSetDenum(A0inf, y + y*x^2 , [c2,d1], [1,2]);
elm[[[2],[2]]] := FractionSetDenum(A0inf, y*2*x^2 - y, [c2,d2], [3,1]);
elm[[[2],[3]]] := FractionSetDenum(A0inf, x^3 - 1, [c2,d3], [1,1]);

aa := CreateCChainElt(C,elm);
a := DCDerivativeI(aa);
GluingAntiderivatives(a);
time a eq  DCDerivativeI( GluingAntiderivatives(a) );
*/
intrinsic GluingAntiderivatives(a::DCChainElt) -> DCChainElt
    {}
    C := a`Parent;
    require C`PowerU ge 1 : "p has to be at least 1";
    dsa := DCDerivativeI(a);
    require dsa eq UnitChain(dsa) : "a has to be in C_II (d'a = 0)";
    belm := AssociativeArray();
    for keyV in subsets(C`CoverV, C`PowerV + 1) do
        aU := ShiftDCCEltIntoU(a, keyV);
        aaU := AntiderivativeAffineKey(aU, C`CoverV, keyV); // TODO: use sometimes the better antiderivatives here...
        for keyU in subsets(C`CoverU, C`PowerU ) do
            belm[[keyU,keyV]] := aaU`Element[keyU];
        end for;
    end for;
    CC := Copy(C);
    CC`PowerU := C`PowerU - 1;
    b := CreateCChainElt(CC, belm);
    // ReducePowers???
    assert2 DCDerivativeI(b) eq a;
    return b; // Or copy for ReducePowers?
end intrinsic;


/////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////
/////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////
/////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////
/////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////
/////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////
/////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////
/////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////
/////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////
/////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////

////////////////////////////////////////////////////////////////////
//                                                                //
//                        Helper Functions                        //
//                                                                //
////////////////////////////////////////////////////////////////////

intrinsic CheckCompleteness(a::DCChainFullElt) -> BoolElt
    {}
    ret := Keys(a`Element) eq { [i, a`Parent`Power - i] : i in [0..a`Parent`Power] };
    ret and:= &and[CheckCompleteness(a`Element[key]) : key in Keys(a`Element)];
    return ret;
end intrinsic;

intrinsic CheckCC(C::DCechChainFull) -> BoolElt
    {}
    tb := GetTraceback();
    SetTraceback(false);
    try
        ret := CheckCurve(C`Curve);
        ret and:= CheckCover(C`Curve,C`CoverU);
        ret and:= CheckCover(C`Curve,C`CoverV);
        ret and:= (C`Power in Integers()) and (C`Power ge 0);
        SetTraceback(tb);
        return ret;
    catch e
        SetTraceback(tb);
        return false;
    end try;
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                     Attribute declarations                     //
//                                                                //
////////////////////////////////////////////////////////////////////

// C^n(U,V,OX) := sum C^(i,n-i)(U,V,OX)
declare type DCechChainFull[DCChainFullElt];

declare attributes DCechChainFull:
    CoverU, CoverV, Curve, Power; // We do not use Type here, since it only makes sense to consider them for additive

declare attributes DCChainFullElt:
    Parent, Element;
    // Element is an AssociativeArray, where Element[[i,j]] the element in C^i(i,j) is (type DChechChain)

intrinsic Copy(C::DCechChainFull) -> DCechChainFull
    {}
    D := New(DCechChainFull);
    D`CoverU := C`CoverU;
    D`CoverV := C`CoverV;
    D`Curve := C`Curve;
    D`Power := C`Power;
    return D;
end intrinsic;

intrinsic CreateCChainElt(C::DCechChainFull, E::Assoc) -> DCChainFullElt
    {}
    a := New(DCChainFullElt);
    a`Parent := Copy(C);
    a`Element := copy_ass_arr(E);
    require CheckCC(C) : "C is wrong"; 
    require CheckCompleteness(a) : "The element given is incomplete";
    return a;
end intrinsic;

// Do I also have to copy the element???? YES!!!
intrinsic Copy(a::DCChainFullElt) -> DCChainFullElt
    {}
    return CreateCChainElt(a`Parent, copy_ass_arr(a`Element));
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                           Printing and parents...              //
//                                                                //
////////////////////////////////////////////////////////////////////

intrinsic Print(C::DCechChainFull)
   {}
   printf "C^n(U,V,O_X): X: %o, n: %o,\nU: %o\nV: %o", C`Curve, C`Power, StringCover(C`CoverU), StringCover(C`CoverV);
end intrinsic;

intrinsic Print(a::DCChainFullElt)
    {}
    Print(a`Parent);
    for key in Keys(a`Element) do
        printf "\np = %o, q = %o:", key[1], key[2];
        ShortPrint(a`Element[key]);
    end for;
end intrinsic;

intrinsic Parent(a::DCChainFullElt) -> DCechChainFull
    {}
    return Copy(a`Parent);
end intrinsic;

intrinsic Power(a::DCChainFullElt) -> RngIntElt
    {}
    return a`Parent`Power;
end intrinsic;

intrinsic Curve(a::DCChainFullElt) -> CurveOverP1
    {}
    return a`Parent`Curve;
end intrinsic;

intrinsic CoverU(a::DCChainFullElt) -> List
    {}
    return a`Parent`CoverU;
end intrinsic;

intrinsic CoverV(a::DCChainFullElt) -> List
    {}
    return a`Parent`CoverV;
end intrinsic;


////////////////////////////////////////////////////////////////////
//                                                                //
//                    Coersing                                    //
//                                                                //
////////////////////////////////////////////////////////////////////

intrinsic ToFullDCC(a::DCChainElt) -> DCChainFullElt
    {}
    CC := Parent(a);
    C := New(DCechChainFull);
    C`Curve := CC`Curve;
    C`CoverU := CC`CoverU;
    C`CoverV := CC`CoverV;
    C`Power := CC`PowerU + CC`PowerV;

    b := UnitChain(C);
    b`Element[[CC`PowerU, CC`PowerV]] := a;
    return b;
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                    Adding and Comparing                        //
//                                                                //
////////////////////////////////////////////////////////////////////

intrinsic 'eq' (C::DCechChainFull, D::DCechChainFull) -> BoolElt
    {}
    return (C`CoverU eq D`CoverU) and (C`CoverV eq D`CoverV) and (C`Curve eq D`Curve) and (C`Power eq D`Power);
end intrinsic;

intrinsic 'eq' (a::DCChainFullElt, b::DCChainFullElt) -> BoolElt
    {}
    ret := a`Parent eq b`Parent;
    if ret then
        ret := ret and Keys(a`Element) eq Keys(b`Element);
        if ret then
            for key in Keys(a`Element) do
                ret := ret and (a`Element[key] eq b`Element[key]);
            end for;
        end if;
    end if;
    return ret;
end intrinsic


intrinsic '+' (a::DCChainFullElt, b::DCChainFullElt) -> DCChainFullElt
    {}
    require a`Parent eq b`Parent : "Parent do not match";
    keys := Keys(a`Element);
    celm := AssociativeArray();
    for key in keys do
        celm[key] := a`Element[key] + b`Element[key];
    end for;
    c := CreateCChainElt(a`Parent, celm);
    return c;
end intrinsic;

intrinsic '-' (a::DCChainFullElt) -> DCChainFullElt
    {}
    b := Copy(a);
    for key in Keys(b`Element) do
        b`Element[key] := -b`Element[key];
    end for;
    return Copy(b); // I return a copy to get the tests in...
end intrinsic;

intrinsic '-' (a::DCChainFullElt, b::DCChainFullElt) -> DCChainFullElt
    {}
    return a + -b;
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                    Unit Chain                                  //
//                                                                //
////////////////////////////////////////////////////////////////////

intrinsic UnitChain(C::DCechChainFull) -> DCChainFullElt
    {}
    Cij := New(DCechChain);
    Cij`CoverU := C`CoverU;
    Cij`CoverV := C`CoverV;
    Cij`Curve := C`Curve;
    elm := AssociativeArray();
    for i in [0..C`Power] do
        Cij`PowerU := i;
        Cij`PowerV := C`Power - i;
        elm[[i,C`Power - i]] := UnitChain(Cij); // It is important that Cij is copied there!!
    end for;
    a := CreateCChainElt(C, elm);
    return a;
end intrinsic;

intrinsic UnitChain(a::DCChainFullElt) -> DCChainFullElt
    {}
    return UnitChain(a`Parent);
end intrinsic;

intrinsic IsUnitChain(a::DCChainFullElt) -> BoolElt
    {}
    return a eq UnitChain(a);
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                    Derivatives                                 //
//                                                                //
////////////////////////////////////////////////////////////////////


intrinsic DCDerivativeI(a::DCChainFullElt) -> DCChainFullElt
    {}
    Cnew := Copy(a`Parent);
    n := a`Parent`Power + 1;
    Cnew`Power := n;

    belm := AssociativeArray();
    C0n := New(DCechChain);
    C0n`Curve := Cnew`Curve;
    C0n`CoverU := Cnew`CoverU;
    C0n`CoverV := Cnew`CoverV;
    C0n`PowerU := 0;
    C0n`PowerV := n;
    belm[[0,n]] := UnitChain(C0n);
    for i in [1..n] do
        belm[[i,n-i]] := DCDerivativeI(a`Element[[i-1,n-i]]);
    end for;

    b := CreateCChainElt(Cnew, belm);
    return b;
end intrinsic

intrinsic IsCBoundaryI(a::DCChainFullElt) -> Bool
    {}
    da := DCDerivativeI(a);
    return da eq UnitChain(da);
end intrinsic;

intrinsic DCDerivativeII(a::DCChainFullElt) -> DCChainFullElt
    {}
    Cnew := Copy(a`Parent);
    n := a`Parent`Power + 1;
    Cnew`Power := n;

    belm := AssociativeArray();
    for i in [0..n-1] do
        belm[[i,n-i]] := DCDerivativeII(a`Element[[i,n-i-1]]);
    end for;
    Cn0 := New(DCechChain);
    Cn0`Curve := Cnew`Curve;
    Cn0`CoverU := Cnew`CoverU;
    Cn0`CoverV := Cnew`CoverV;
    Cn0`PowerU := n;
    Cn0`PowerV := 0;
    belm[[n,0]] := UnitChain(Cn0);

    b := CreateCChainElt(Cnew, belm);
    return b;
end intrinsic;

intrinsic IsCBoundaryII(a::DCChainFullElt) -> Bool
    {}
    da := DCDerivativeII(a);
    return da eq UnitChain(da);
end intrinsic;

intrinsic DCDerivative(a::DCChainFullElt) -> DCChainFullElt
    {}
    return DCDerivativeI(a) + DCDerivativeII(a);
end intrinsic;

intrinsic IsCBoundary(a::DCChainFullElt) -> Bool
    {}
    da := DCDerivative(a);
    return da eq UnitChain(da);
end intrinsic;

/*
intrinsic DCDerivative(a::DCChainFullElt) -> DCChainFullElt
    {}
    Cnew := Copy(a`Parent);
    n := a`Parent`Power + 1;
    Cnew`Power := n;

    belm := AssociativeArray();
    belm[[0,n]] := DCDerivativeII(a`Element[[0,n-1]]);
    for i in [1..n-1] do
        belm[[i,n-i]] := DCDerivativeI(a`Element[[i-1,n-i]]) + DCDerivativeII(a`Element[[i,n-i-1]]);
    end for;
    belm[[n,0]] := DCDerivativeI(a`Element[[n-1,0]]);

    b := CreateCChainElt(Cnew, belm);
    return b;
end intrinsic;
*/


////////////////////////////////////////////////////////////////////
//                                                                //
//                        Switching U and V                       //
//                                                                //
////////////////////////////////////////////////////////////////////

intrinsic SwitchUAndV(C::DCechChainFull) -> DCechChainFull
    {}
    D := New(DCechChainFull);
    D`Curve := C`Curve;
    D`CoverU := C`CoverV;
    D`CoverV := C`CoverU;
    D`Power := C`Power;
    return D;
end intrinsic;

intrinsic SwitchUAndV(a::DCChainFullElt) -> DCChainFullElt
    {} 
    elm := AssociativeArray();
    for key in Keys(a`Element) do
        elm[[key[2],key[1]]] := SwitchUAndV(a`Element[key]);
    end for;
    b := CreateCChainElt(SwitchUAndV(a`Parent), elm);
    return b;
end intrinsic;




////////////////////////////////////////////////////////////////////
//                                                                //
//                        Antiderivative CII                      //
//                                                                //
////////////////////////////////////////////////////////////////////

intrinsic InCII(a::DCChainFullElt) -> BoolElt
    {}
    return (a eq ToFullDCC(a`Element[[0,Power(a)]])) and IsCBoundaryI(a);
end intrinsic;

intrinsic InCI(a::DCChainFullElt) -> BoolElt
    {}
    return (a eq ToFullDCC(a`Element[[Power(a),0]])) and IsCBoundaryII(a);
end intrinsic;

/*
Given:
    - a in C^n(U,V; OX), such that da in CII^{n+1}(U,V;OX)
Return
    - b in C^{n-1}(U,V;OX) such that a - db in CII^n(U,V;OX)
Theory: Diss
Test:
X := CreateEllipticCurveOverP1(Rationals(),1,1);
kx<x> := BaseRing(X`A0inf);
A<y> := X`A0inf;
b1 := (1 + y/x^2 + 1/x); b2 := (1 - y/x^2 - 1/x); c1 := (1+y); c2 := (1-y); V := [* [b1,b2],[c1,c2] *];
a1 := (1 + y^2/x^4 + 1/x^3); a2 := 1 - y^2/x^4 - 1/x^3; d1 := x*c1; d2 := x*c2; d3 := x + 1; U := [* [a1,a2], [d1,d2,d3] *];

C := New(CechChain);
C`Cover := V;
C`Curve := Copy(X);
C`Power := 1;
C`Type := "add";
C`Localisation := false;

// The chain-element:
elm := AssociativeArray();
elm[[1,2]] := FractionSetDenum(A, -x*(y+1), [c1,c2], [1,1]);
elm[[-1,2]] := FractionSetDenum(A, (-x*(y+1) + x)/x^2, [b1,c2], [1,3]);
elm[[-2,2]] := FractionSetDenum(A, y/x + y*x, [b2,c2], [2,1]);
elm[[-2,-1]] := FractionSetDenum(A, y/x^2 - 1/x, [b1,b2], [2,2]);
elm[[-1,1]] := FractionSetDenum(A, y*x - 1/x, [b1,c1], [0,2]);
elm[[-2,1]] := FractionSetDenum(A, 1 + x - 1/x, [b2,c1], [2,1]);
a := CreateCChainElt(C,  elm);
aII := ToFullDCC(IsoCToCII(a, U));
InCII(aII);
AntiderivativeCII(aII); // This is the unit chain, since aII is already iin CII...
*/
intrinsic AntiderivativeCII(a::DCChainFullElt) -> DCChainFullElt
    {}
    require InCII(DCDerivative(a)) : "da has to be in CII^{n+1}(U,V;OX)";
    ak := Copy(a);
    Cb := Copy(a`Parent); // This has a copy...
    n := Power(a);
    Cb`Power -:= 1;
    bk := UnitChain(Cb);
    b := UnitChain(Cb);

    for k in Reverse([1..n]) do
        bk := ToFullDCC( GluingAntiderivatives(ak`Element[[k,n-k]]) );
        ak := ak - DCDerivative(bk);
        b := b + bk;
    end for;
    assert InCII(a - DCDerivative(b));
    return b;
end intrinsic;

intrinsic AntiderivativeCI(a::DCChainFullElt) -> DCChainFullElt
    {}
    ret := SwitchUAndV(AntiderivativeCII(SwitchUAndV(a)));
    assert InCI(a - DCDerivative(ret));
    return ret;
end intrinsic;


////////////////////////////////////////////////////////////////////
//                                                                //
//                        Antiderivative Double Complex           //
//                                                                //
////////////////////////////////////////////////////////////////////

/*
Given:
    - a in C_0^n(U,V;OX)
        . n >= 2
        . V standard cover
Return:
    - b in C^{n-1}(U,V;OX) such that a = db
*/
intrinsic AntiderivativeDoubleComplex(a::DCChainFullElt) -> DCChainFullElt
    {}
    n := Power(a);
    require n ge 2 : "The power has to be at least 2";
    require IsStandardCover(Curve(a), CoverV(a)) : "V has to be the standard cover";
    require IsCBoundary(a) : "da has to be 0";

    b := AntiderivativeCII(a); // Since CII = 0 for V the standard cover, we get a = db

    assert a eq DCDerivative(b);

    return b;
end intrinsic;

intrinsic IsoCIIToC(a::DCChainFullElt) -> CChainElt
    {}
    require InCII(a) : "a has to be in C_II";
    return IsoCIIToC(a`Element[[0,Power(a)]]);
end intrinsic;

/*
Given:
    - a in C_0^n(U,OX)
        . n >= 2
Return
    - b in C^{n-1}(U,OX) such that a = db
test:
X := CreateEllipticCurveOverP1(Rationals(),1,1);
kx<x> := BaseRing(X`A0inf);
A<y> := X`A0inf;
b1 := (1 + y/x^2 + 1/x); b2 := (1 - y/x^2 - 1/x); c1 := (1+y); c2 := (1-y); U := [* [b1,b2],[c1,c2] *];
C := New(CechChain); C`Cover := U; C`Curve := Copy(X); C`Power := 2; C`Type := "add"; C`Localisation := false;
// First test:
a := UnitChain(C);
time AntiderivativeCechChain(a);
// Real test: (make the powers bigger....)
C := New(CechChain); C`Cover := U; C`Curve := Copy(X); C`Power := 1; C`Type := "add"; C`Localisation := false;
elm := AssociativeArray();
elm[[1,2]] := FractionSetDenum(A, -x*(y+1), [c1,c2], [1,2]);
elm[[-1,2]] := FractionSetDenum(A, (-x*(y+1) + x)/x^2, [b1,c2], [1,2]);
elm[[-2,2]] := FractionSetDenum(A, y/x + y*x, [b2,c2], [2,3]);
elm[[-2,-1]] := FractionSetDenum(A, y/x^2 - 1/x, [b1,b2], [2,1]);
elm[[-1,1]] := FractionSetDenum(A, y*x - 1/x, [b1,c1], [2,2]);
elm[[-2,1]] := FractionSetDenum(A, 1 + x - 1/x, [b2,c1], [2,3]);
// elm[[1,2]] := FractionSetDenum(A, -x*(y+1), [c1,c2], [1,2]);
// elm[[-1,2]] := FractionSetDenum(A, (-x*(y+1) + x)/x^2, [b1,c2], [1,2]);
// elm[[-2,2]] := FractionSetDenum(A, y/x + y*x, [b2,c2], [2,1]);
// elm[[-2,-1]] := FractionSetDenum(A, y/x^2 - 1/x, [b1,b2], [2,1]);
// elm[[-1,1]] := FractionSetDenum(A, y*x - 1/x, [b1,c1], [2,1]);
// elm[[-2,1]] := FractionSetDenum(A, 1 + x - 1/x, [b2,c1], [2,1]);
aa := CreateCChainElt(C, elm);
a := CDerivative(aa);
time b := AntiderivativeCechChain(a);
*/
intrinsic AntiderivativeCechChain(a::CChainElt) -> CChainElt
    {}
    require Power(a) ge 2 : "The power has to be at least 2";
    require IsCBoundary(a) : "da has to be 0";

    aD := IsoCToCII(a, StandardCover(Curve(a)));
    aDSwitch := SwitchUAndV(aD);
    bDSwitch := AntiderivativeDoubleComplex( ToFullDCC( aDSwitch ));
    bD := SwitchUAndV(bDSwitch);
    cD := AntiderivativeCII(bD);
    eD := bD - DCDerivative(cD);
    assert2 ToFullDCC(aD) eq DCDerivative(eD);
    e := IsoCIIToC(eD);
    assert2 eD eq ToFullDCC(IsoCToCII(e, StandardCover(Curve(a))));
    assert a eq CDerivative(e);
    return e;
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                      Lifting                                   //
//                                                                //
////////////////////////////////////////////////////////////////////




/*
Given:
    - a in C^p(U,OX^*) or C^p(U,OX)
Return:
    - a preimage in C^p(U,OX'^*) or C^p(U,OX'), with X' being less reduced
Note: Use ChangingCurve instead, this is obsolete
Test:
X := CreateEllipticCurveOverP1(Rationals(),1,1);
A<y> := X`A0inf;
kx<x> := BaseRing(A);
// The chains:

c1 := (1+y)/2;
c2 := (1-y)/2;
U := [* [A!1], [c1,c2] *];

C := New(CechChain);
C`Cover := U;
C`Curve := Copy(X);
C`Power := 1;
C`Type := "mult";
C`Localisation := false;


// The chain-element:
elm := AssociativeArray();
elm[[1,2]] := FractionSetDenum(A, -x*(y+1) / 4, [c1,c2],  [1,1], (-(x^2+1)*(y-1)/4), [1,1]);
elm[[-1, 1]] := FractionSetDenum(A,  A!1, [A!1,c1], [0,0], A!1, [0,0] );
elm[[-1, 2]] := FractionSetDenum(A,  -x/2, [A!1,c2], [0,1], (y-1)/x, [0,0] );
a := CreateCChainElt(C,  elm);
SimpleLiftingCC(a);
*/
intrinsic SimpleLiftingCC(a::CChainElt) -> CChainElt
    {}
    assert2 FractionBaseRing(a) eq Curve(a)`A0inf;
    X := a`Parent`Curve;
    XX := CreateEllipticCurveOverP1(X`BaseField, X`a, X`b : Power := X`Power + 1);
    CC := Copy(a`Parent);
    CC`Curve := XX;
    CC`Cover := lift_cover(Cover(a), XX`A0inf, XX`P0inf);
    // CC := ChangePower(a`Parent, 1);
    // XX := CC`Curve;

    elm := AssociativeArray();
    for key in Keys(a`Element) do
        elm[key] := LiftFraction(a`Element[key], XX`A0inf, XX`P0inf);
    end for;
    aa := CreateCChainElt(CC, elm);
    return aa;
end intrinsic;

// Does the same, but such that the target curve is given
// Is sometimes important for the polynomial ring to be exactly the same
intrinsic ChangingCurve(a::CChainElt, n::RngIntElt : U := false) -> CChainElt
    {}
    assert2 FractionBaseRing(a) eq Curve(a)`A0inf;
    if n eq 0 then
        return a;
    end if;
    // CC := Copy(a`Parent);
    // CC`Curve := X;
    // CC`Cover := lift_cover(Cover(a), X`A0inf, X`P0inf);
    CC := ChangePower(a`Parent, n : U := U);
    X := CC`Curve;
    elm := AssociativeArray();
    if n gt 0 then
        for key in Keys(a`Element) do
            if not Type(U) eq BoolElt then
                aelmkey := Copy(a`Element[key]);
                if not aelmkey`Denominators eq GetDenominators(a, key) then
                    aelmkey := ExpandDenominators(aelmkey, GetDenominators(a, key));
                    assert aelmkey`Denominators eq GetDenominators(a, key);
                end if;
                elm[key] := LiftFraction(aelmkey, X`A0inf, X`P0inf, n : denoms := GetDenominators(U, key));
            else
                elm[key] := LiftFraction(a`Element[key], X`A0inf, X`P0inf, n);
            end if;
        end for;       
    else
        for key in Keys(a`Element) do
            elm[key] := PushDownFraction(a`Element[key], X`A0inf, X`P0inf);
        end for;
    end if;
    aa := CreateCChainElt(CC, elm);

    if n lt 0 and HasAttribute(a, "StandardRep") then
        aa`StandardRep := [* ChangingCurve(a`StandardRep[1], n), ChangingCurve(a`StandardRep[2], n) *];
        // assert3 CheckStandardRep(aa); // This really slows us down...
    end if;

    return aa;
end intrinsic;

intrinsic ChangePower(a::CChainElt, n::RngIntElt : U := false) -> CChainElt
    {}
    return ChangingCurve(a, n : U := U);
end intrinsic;

intrinsic ChangePowerTo(a::CChainElt, n::RngIntElt : U := false) -> CChainElt
    {}
    return ChangePower(a, -a`Parent`Curve`Power + n : U := U);
end intrinsic;

// Given a nilpotent, calculate (1+a)^-1 - 1
// If a^n = 0, then (1+a)^-1 = 1 - a + ... +- a^(n-1);
function one_plus_niltotent_inverse(a)
    b := -a; // since a is a fraction...
    c := Copy(b);
    while b ne a`Parent`BaseRing!0 do
        b *:= -a;
        c +:= b;
    end while;
    assert3 (a`Parent`BaseRing!1+a)*(a`Parent`BaseRing!1+c) eq a`Parent`BaseRing!1;
    return c;
end function;

/*
Given:
    - a in C^p(U, NX)
Return:
    - 1 + a in C^p(U, 1 + NX)
*/
intrinsic OXToOXS(a::CChainElt) -> CChainElt
    {}
    assert2 a`Parent`Type eq "add";
    assert2 InNX(a);
    elm := AssociativeArray();
    A := FractionBaseRing(a);
    // ainv := ExtendedBinomialAdd(a, a`Parent`Curve`BaseField!-1);
    // I thought this was a shortcut, but it only works if da = 0, which does not have to be the case
    // I think this is bad anyway...
    for key in Keys(a`Element) do
        aelm := a`Element[key];
        // aelminv := ainv`Element[key];
        aelminv := one_plus_niltotent_inverse(aelm);
        // elm[key] := FractionSetDenum(A, TotalDenominator(aelm) + aelm`Numerator, aelm`Denominators, aelm`Powers, TotalDenominator(aelm) - aelm`Numerator, aelm`Powers);
        // This only works if a^2 = 0...
        // elm[key] := A!1 + aelm;
        elm[key] := FractionSetDenum(A, TotalDenominator(aelm) + aelm`Numerator, aelm`Denominators, aelm`Powers, TotalDenominator(aelminv) + aelminv`Numerator, aelminv`Powers);
        end for;
    C := Copy(a`Parent);
    C`Type := "mult";
    return CreateCChainElt(C, elm);
end intrinsic;

/*
Given:
    - 1 + a in C^p(U, 1 + NX)
Return:
    - a in C^p(U, NX)
*/
intrinsic OXSToOX(a::CChainElt) -> CChainElt
    {}
    assert2 a`Parent`Type eq "mult";
    aa := Copy(a);
    aa`Parent`Type := "add";
    for key in Keys(aa`Element) do
        aa`Element[key] := aa`Element[key] - BaseRing(aa`Element[key])!1;
    end for;
    assert InNX(aa);
    return aa;
end intrinsic;

/*
Given:
    - X, Y Curves, with Y with X one less reduces...
    - a in C_0^1(U, OX^*)
Return:
    - b in C_0^1(U, OY^*) a preimage
Theory: Diss
Test:
X := CreateEllipticCurveOverP1(Rationals(),1,1);
A<y> := X`A0inf;
kx<x> := BaseRing(A);
// The chains:

c1 := (1+y)/2;
c2 := (1-y)/2;
U := [* [A!1], [c1,c2] *];

C := New(CechChain);
C`Cover := U;
C`Curve := X;
C`Power := 1;
C`Type := "mult";
C`Localisation := false;


// The chain-element:
elm := AssociativeArray();
elm[[1,2]] := FractionSetDenum(A, -x*(y+1) / 4, [c1,c2],  [1,1], (-(x^2+1)*(y-1)/4), [1,1]);
elm[[-1, 1]] := FractionSetDenum(A,  A!1, [A!1,c1], [0,0], A!1, [0,0] );
elm[[-1, 2]] := FractionSetDenum(A,  -x/2, [A!1,c2], [0,1], (y-1)/x, [0,0] );
a := CreateCChainElt(C,  elm);
IsCBoundary( ChangingCurve(b, 1));
LiftingCycleCC(a);

b1 := (1 + y/x^2 + 1/x); b2 := (1 - y/x^2 - 1/x); d1 := (1+y); d2 := (1-y); V := [* [b1,b2],[d1,d2] *];
 
W, sigWU, sigWV := CommonRefinement(X, U, V);
b := PassingToRefinement(a, W, sigWU);
IsCBoundary(b);
IsCBoundary( ChangingCurve(b, 1));
time bb := LiftingCycleCC(b);
b eq ChangingCurve(bb, -1);
////////////////////
// add:
X := CreateEllipticCurveOverP1(Rationals(),1,1);
A<y> := X`A0inf; kx<x> := BaseRing(A);
c1 := (1+y)/2;c2 := (1-y)/2; U := StandardCover(X);

C := New(CechChain); C`Cover := U; C`Curve := Copy(X); C`Power := 1; C`Type := "add";
C`Localisation := false;
elm := AssociativeArray();
elm[[-1,1]] := FractionSetDenum(A, -x*(y+1) / 4, [A!1,A!1],  [1,1]);
a := CreateCChainElt(C,  elm);
IsCBoundary(a);
IsCBoundary( ChangingCurve(b, 1));
LiftingCycleCC(a);

b1 := (1 + y/x^2 + 1/x); b2 := (1 - y/x^2 - 1/x); d1 := (1+y); d2 := (1-y); V := [* [b1,b2],[d1,d2] *];
W, sigWU, sigWV := CommonRefinement(X, U, V);
b := PassingToRefinement(a, W, sigWU);
IsCBoundary(b);
IsCBoundary( ChangingCurve(b, 1));

time bb := LiftingCycleCC(b);
// one not trivial:
X := CreateEllipticCurveOverP1(Rationals(),1,1);
A<y> := X`A0inf; kx<x> := BaseRing(A);
c1 := (1+y)/2;c2 := (1-y)/2; U := StandardCover(X);

C := New(CechChain); C`Cover := U; C`Curve := Copy(X); C`Power := 1; C`Type := "add";
C`Localisation := false;
elm := AssociativeArray();
elm[[-1,1]] := FractionSetDenum(A, -x*(y+1) / 4, [A!1,A!1],  [1,1]);
a := CreateCChainElt(C,  elm);
b1 := (1 + y/x^2 + 1/x); b2 := (1 - y/x^2 - 1/x); d1 := (1+y); d2 := (1-y); V := [* [b1,b2],[d1,d2] *];
W, sigWU, sigWV := CommonRefinement(X, U, V);
b := PassingToRefinement(a, W, sigWU);

C0 := New(CechChain); C0`Cover := W; C0`Curve := X; C0`Power := 0; C0`Type := "add";
C0`Localisation := false;
elm := AssociativeArray();
elm[[-1]] := FractionSetDenum(A, (y+1)/x^2, [b1], [2]);
elm[[-2]] := FractionSetDenum(A, (y)*2/x^2, [b2], [1]);
elm[[1]] := FractionSetDenum(A, y*x, [d1], [2]);
elm[[2]] := FractionSetDenum(A, 2*y*x^2 - x, [d2], [0]);
b0 := CreateCChainElt(C0, elm);

c := b + CDerivative(b0);
LiftingCycleCC(c);
Note: This is obsolete, use BetterLiftingCycleCC for additive
*/
intrinsic LiftingCycleCC(a::CChainElt) -> CChainElt
    {}
    require IsCBoundary(a) : "da has to be 0";
    if a`Parent`Type eq "mult" then
        ls := ChangingCurve(a, 1);
        // Copy(ls : check_numerators := true);
        k := CDerivative(ls);

        kelm := k`Element;
        for key in Keys(kelm) do
            kelm[key] := kelm[key] - BaseRing(kelm[key])!1;
        end for;
        COX := Copy(Parent(k));
        COX`Type := "add";
        kOX := CreateCChainElt(COX, kelm);
        ksOX := AntiderivativeCechChain(kOX);
        ks := OXToOXS(ksOX);

        l := CombineCC(ls, Inverse(ks));
        assert2 IsCBoundary(l);
        // assert2 ChangingCurve(l, -1) eq a;
    else
        ls := ChangingCurve(a, 1);
        l := CDerivative(ls);
        ks := AntiderivativeCechChain(l);
        l := ls - ks;
        assert2 IsCBoundary(l);
        assert2 ChangingCurve(l, -1) eq a;
    end if;
    return l;
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                      Basis of the kernel                       //
//                                                                //
////////////////////////////////////////////////////////////////////

/*
Given:
    - ( C^1(U,V; OX), where V is the standard cover )
    - (C^1(U, OX) for easier calculations...)
    - bV in C_0^1(V, OX)
        . bF the image of bV under the injection C_0^1(V, OX) -> C_0^1_II(U,V; OX)
        . bU the image of bV under the refinement map C_0^1(V, OX) -> C_0^1(U, OX)
        . bb the image of bU under the injection C_0^1(U, OX) -> C_0^1_I(U,V; OX)
Return:
    - u in C^0(U,V; OX) such that bb = bF - du
Theory:
    Serre, p.34, prop 4
*/
intrinsic DifferenceMapToStandard(C::CechChain, bV::CChainElt) -> DCChainFullElt
    {}
    assert C`Power eq 1;
    assert2 IsStandardCover(bV`Parent`Curve, bV`Parent`Cover);

    U := C`Cover;
    V := bV`Parent`Cover;
    X := C`Curve;

    b := IsoCToCII(bV, U);

    Cu := Copy(b`Parent); // should be C^(0,1)(U,V);
    Cu`PowerV := 0;
    uelm := AssociativeArray();
    for key in full_keys_double_cover(U, V, 1, 1) do
        key_unsorted := [ Sign(key[1][1]), key[2][1] ];
        if #key_unsorted eq #Set(key_unsorted) then
        // It would probably be good to put this if into elm_not_sorted_key, but I would have
        // to give the function the ring to return 0 / 1 in...
            uelm[key] := Copy(elm_not_sorted_key( bV`Element, key_unsorted , "add"));
            uelm[key]`Powers := [0,0];
            uelm[key]`Denominators := [ get_denominator(U, key[1][1]), Cu`CoverV[1][1] ];
        // I do not differentiate between what key[2] is, since the second denominator is always 1.
        // I do not simply write 1, since that would be the wrong 1 (not in A0inf)
        // Cu`Curve`A0inf!1 would probably also work..
        else
            uelm[key] := NumberToFraction(X`A0inf!0);
        end if;
    end for;
    u := ToFullDCC( CreateCChainElt(Cu, uelm) );

    if GetAssertions() ge 2 then
        bF := ToFullDCC(b);
        bU := MapFromStandard(C)(bV);
        bb := ToFullDCC( IsoCToCI(bU, V) );
        assert2 bb eq bF - DCDerivative(u);
    end if;
    return u;
end intrinsic;

/*
Given:
    - a in C_0^1(U,OX)
Return:
    - b in C_0^1(V,OX)
        . V standard cover
        . c in C_0^1(U,OX) refinement of c
    - as in C^0(U,OX):
    - c = a +  d(as)
Theory: Diss
Test:
X := CreateEllipticCurveOverP1(Rationals(),1,1);
kx<x> := BaseRing(X`A0inf);
A<y> := X`A0inf;
b1 := (1 + y/x^2 + 1/x); b2 := (1 - y/x^2 - 1/x); c1 := (1+y); c2 := (1-y); U := [* [b1,b2],[c1,c2] *];
C := New(CechChain); C`Cover := U; C`Curve := Copy(X); C`Power := 0; C`Type := "add"; C`Localisation := false;
elm := AssociativeArray();
elm[[-1]] := FractionSetDenum(A, (y+1)/x^2, [b1], [2]);
elm[[-2]] := FractionSetDenum(A, (y+1)*2/x^2, [b2], [1]);
elm[[1]] := FractionSetDenum(A, y*x, [c1], [2]);
elm[[2]] := FractionSetDenum(A, 2*y*x^2 - x, [c2], [0]);
aa := CreateCChainElt(C, elm);
a := CDerivative(aa);
IsCBoundary(a);
IsoToStandardCover(a);
*/
intrinsic IsoToStandardCover(a::CChainElt) -> List
    {}
    assert2 IsCBoundary(a);
    assert2 a`Parent`Type eq "add";
    assert2 a`Parent`Power  eq 1;
    C := a`Parent;
    V := StandardCover(C`Curve);

    D := New(DCechChainFull);
    D`Curve := C`Curve;
    D`CoverU := C`Cover;
    D`CoverV := V;
    D`Power := C`Power;

    aD := ToFullDCC( IsoCToCI(a, V) );
    ba := AntiderivativeCII(aD);
    dba := DCDerivative(ba);
    bD := aD - dba;
    b := IsoCIIToC(bD);

    // sigma := RefinementOfStandardCover(C`Curve, C`Cover);
    // c := PassingToRefinement(b,C`Cover,sigma);
    c := MapFromStandard(a)(b);

    // if Power(a) le 1 then
    //     CC := Parent(aD);
    //     CC`Power -:= 1;
    //     daaa := UnitChain(CC);
    //     dastuff := UnitChain(CC);
    // else
    //     daaa := DCDerivative(AntiderivativeCI(AntiderivativeCI(aD)));
    //     dastuff := DCDerivative(AntiderivativeCI(-ba - AntiderivativeCI(-dba)));
    // end if;
    // astuff := AntiderivativeCI(bD);
    // taD := daaa - ba - dastuff - astuff;

    // I have decided to do this only for p = 1:
    u := DifferenceMapToStandard(a`Parent, b);
    taDnew := u + ba;
    
    // assert3 aD + DCDerivative(taD) eq bD - DCDerivative(astuff);

    // bb := ToFullDCC( IsoCToCI( c, V ) );

    // assert3 aD + DCDerivative(taD) eq bD - DCDerivative(astuff);
    // assert3 aD + DCDerivative(taD) eq bb + DCDerivative(u) - DCDerivative(astuff);
    // assert3 aD - bb eq DCDerivative(u - astuff - taD);
    // // astuff cancels out...
    // assert3 InCI(u - astuff - taD);
    // the reason this is true: v := u - astuff - taD in C^(0,0)
    // We have dv = aD - bb in CI subset C^(1,0)
    // dv = dIv + dIIv, where dIb in C^(1,0), dIIb in C^(0,1)
    // since dv in C^(1,0), we get dIIv = 0, and therefore v in CI
    // assert3 aD - bb eq ToFullDCC( IsoCToCI( a - c, V ) );

    // ta2 := MapFromStandard(ChangeP(a`Parent, -1))(IsoCIIToC(astuff)); this is wrong...
    // ta := IsoCIIToC(SwitchUAndV(taD)) + ta2;
    ta := -IsoCIIToC(SwitchUAndV(taDnew));
    // ta := IsoCIToC(taD);
    assert a + CDerivative(ta) eq c;

    return [* b, ta *];
end intrinsic;


intrinsic StandardRep(~a::CChainElt)
    {}
    assert3 a`Parent`Type eq "add";
    if not HasAttribute(a, "StandardRep") then
        a`StandardRep := IsoToStandardCover(a);
    end if;
end intrinsic;

intrinsic StandardRep(a::CChainElt) -> List
    {}
    StandardRep(~a);
    return a`StandardRep;
end intrinsic;

/*
Given:
    - a in C^0(U, OX)
Return:
    - da in C_0^1(U, OX), but with the standard rep [* 0, -a*]
*/
intrinsic CDerivativeWithStandardRep(a::CChainElt) -> CChainElt
    {}
    da := CDerivative(a);
    assert a`Parent`Type eq "add";
    CS := Copy(da`Parent);
    CS`Cover := StandardCover(a`Parent`Curve);
    da`StandardRep := [* UnitChain(CS), -a *];
    assert3 CheckStandardRep(da);
    return da;
end intrinsic;

/*
Given:
    - C a Chech-Chain
    - key a position
    - Pow a set of Powers
Return
    - a in C such that
        . a`Element[key]`Numerator = 1
        . a`Element[key]`Powers = Pow
        . a`Element[other_key] = 0
*/
intrinsic GeneratorCechChain(C::CechChain, key::SeqEnum, Pow::SeqEnum) -> CChainElt
    {}
    assert2 #key eq #Pow;
    assert2 #key eq C`Power + 1;
    a := UnitChain(C);
    a`Element[key]`Numerator := C`Curve`A0inf!1;
    a`Element[key]`Denominators := GetDenominators(C, key);
    a`Element[key]`Powers := Pow;
    return a;
end intrinsic;

/*
Let U be the standard cover.
We then have C^1(U,OX) = A0inf. This makes this explicit.
*/
intrinsic A0infToCCElt(a::RngUPolResElt, C::CechChain) -> CChainElt
    {}
    elm := AssociativeArray();
    elm[[-1,1]] := FractionSetDenum(C`Curve`A0inf, a, [C`Curve`A0inf!1,C`Curve`A0inf!1], [0,0]);
    return CreateCChainElt(C, elm);
end intrinsic;

// This time a given in C`Curve`H`A, the we have to get the right ring...
intrinsic A0infToCCElt(a::RngMPolResElt, C::CechChain) -> CChainElt
    {}
    return A0infToCCElt(SwitchA0infAH(a, C`Curve),C);
end intrinsic;

// This time we start with the CChainElt
intrinsic A0infToCCElt(a::CChainElt) -> CChainElt
    {}
    return SwitchA0infAH(a`Element[[-1,1]]`Numerator, a`Parent`Curve);
end intrinsic;

// intrinsic A0infToCCElt(a::RngUPolResElt, X::CurveOverP1) -> CChainElt
//     {}
//     C := New(CechChain);
//     C`Curve := X;
//     C`Power := 1;
//     C`Cover := StandardCover(X);
//     C`Localisation := false;
//     C`Type := "add";
//     return A0infToCCElt(a, C);
// end intrinsic;

function switch_family_from_standard_H1(C,F);
    X := C`Curve;
    // sigma := RefinementOfStandardCover(X, C`Cover);

    // CS := New(CechChain);
    // CS`Curve := X;
    // CS`Power := 1;
    // CS`Cover := StandardCover(X);
    // CS`Localisation := false;
    // CS`Type := "add";
    CS := Copy(C);
    CS`Cover := StandardCover(X);

    FStandard := [ A0infToCCElt(b, CS) : b in F ];
    // FC := [ PassingToRefinement(b, C, sigma) : b in FStandard];
    FC := [ MapFromStandard(C)(b) : b in FStandard];
    return FC;
end function;

intrinsic SwitchFamilyFromStandardH1(C::CechChain, F::.) -> .
    {}
    return switch_family_from_standard_H1(C,F);
end intrinsic;

/*
Test:
X := CreateEllipticCurveOverP1(Rationals(),1,1);
kx<x> := BaseRing(X`A0inf);
A<y> := X`A0inf;
b1 := (1 + y/x^2 + 1/x); b2 := (1 - y/x^2 - 1/x); c1 := (1+y); c2 := (1-y); U := [* [b1,b2],[c1,c2] *];
C := New(CechChain); C`Cover := U; C`Curve := Copy(X); C`Power := 1; C`Type := "add"; C`Localisation := false;
BasisH1OX(C);
X := CreateEllipticCurveOverP1(Rationals(),1,1 : Power := 2);
kx<x> := BaseRing(X`A0inf);
A<y> := X`A0inf;
b1 := (1 + y/x^2 + 1/x); b2 := (1 - y/x^2 - 1/x); c1 := (1+y); c2 := (1-y); U := [* [b1,b2],[c1,c2] *];
C := New(CechChain); C`Cover := U; C`Curve := Copy(X); C`Power := 1; C`Type := "add"; C`Localisation := false;
BasisH1OX(C);
B := BasisKernelH1OX(C);
&and[IsUnitChain(ChangingCurve(b, -1)) : b in B];  
*/

intrinsic BasisH1OX(~C::CechChain)
    {}
    assert C`Power eq 1; // "p has to be 1";
    if not HasAttribute(C, "BasisH1") then
        CalculateBasis(~C`Curve`H);
        Basis := C`Curve`H`B;

        BasisC := switch_family_from_standard_H1(C, Basis);
        C`BasisH1 := BasisC;
    end if;
end intrinsic;



intrinsic BasisH1OX(C::CechChain) -> SeqEnum
    {}
    BasisH1OX(~C);
    return C`BasisH1;
end intrinsic;

intrinsic BasisKernelH1OX(C::CechChain) -> SeqEnum
    {}
    require C`Power eq 1 : "p has to be 1";
    require C`Curve`Power gt 1 : "X must not be reduced";

    _, Proj :=  ChangePower(C, -1 : ReturnProj := true);

    BasisOfKernel(~Proj);

    Basis := Proj`BasisKernel;

    BasisC := switch_family_from_standard_H1(C, Basis);
    assert3 &and[ InKernelC(b) : b in BasisC ];
    return BasisC;
end intrinsic;

/*
Given
    - a in C_0^1(U,OX)
    - B as calculated with BasisH1OX (implicit)
return
    - lambda in k^#B
    - ta in C^0(U,OX)
such that
    - a = sum lambda[i] B[i] + d(ta)
Test:
X := CreateEllipticCurveOverP1(Rationals(),1,1 : Power := 2);
kx<x> := BaseRing(X`A0inf);
A<y> := X`A0inf;
b1 := (1 + y/x^2 + 1/x); b2 := (1 - y/x^2 - 1/x); c1 := (1+y); c2 := (1-y); U := [* [b1,b2],[c1,c2] *];
C := New(CechChain); C`Cover := U; C`Curve := Copy(X); C`Power := 0; C`Type := "add"; C`Localisation := false;
elm := AssociativeArray();
elm[[-1]] := FractionSetDenum(A, (y+1)/x^2, [b1], [2]);
elm[[-2]] := FractionSetDenum(A, (y+1)*2/x^2, [b2], [1]);
elm[[1]] := FractionSetDenum(A, y*x, [c1], [2]);
elm[[2]] := FractionSetDenum(A, 2*y*x^2 - x, [c2], [0]);
aa := CreateCChainElt(C, elm);
a := CDerivative(aa);
IsCBoundary(a);
B := BasisH1OX(a`Parent);
CoordinateMapH1(a);

// Now real test: find an a which is not db for some b in C(U,OX), but still da = 0
X := CreateEllipticCurveOverP1(Rationals(),1,1 : Power := 2);
kx<x> := BaseRing(X`A0inf);
A<y> := X`A0inf;
b1 := (1 + y/x^2 + 1/x); b2 := (1 - y/x^2 - 1/x); c1 := (1+y); c2 := (1-y); U := [* [b1,b2],[c1,c2] *];
C := New(CechChain); C`Cover := StandardCover(X); C`Curve := Copy(X); C`Power := 1; C`Type := "add"; C`Localisation := false;
aStandard := A0infToCCElt(y^2 + y/x + 2*(y -x^2), C);
IsCBoundary(aStandard);
C := Copy(C); C`Cover := U;
sigma := RefinementOfStandardCover(X, U);
a := PassingToRefinement(aStandard, C, sigma);
CoordinateMapH1(a);
*/

function switch_coord_map_from_stand(coord, Arg1, a);
    aStandard := StandardRep(a)[1];
    aH := SwitchA0infAH(aStandard`Element[[-1,1]]`Numerator, a`Parent`Curve);
    lambda, a0, ainf := coord(Arg1, aH);
    // assert3 aH eq  seq_to_elt(a`Parent`Curve`H`B, lambda) + a0 + ainf;
    // assert3 a eq MapFromStandard(a`Parent)(aStandard);

    CC := Copy(aStandard`Parent);
    CC`Power -:= 1;
    elm := AssociativeArray();
    elm[[-1]] := FractionSetDenum(CC`Curve`A0inf, SwitchA0infAH(-ainf, a`Parent`Curve), [], []);
    elm[[1]] := FractionSetDenum(CC`Curve`A0inf, SwitchA0infAH(a0, a`Parent`Curve), [], []);
    taStandard := CreateCChainElt(CC,elm);

    // Testing...
    // CCC := Copy(aStandard`Parent);
    // elm := AssociativeArray();
    // elm[[-1,1]] := FractionSetDenum(CCC`Curve`A0inf, SwitchA0infAH(a0 + ainf, a`Parent`Curve), [],[]);
    // atest := CreateCChainElt(CCC, elm);
    // "--------------";
    // a0;
    // "..............";
    // ainf;
    // "..............";
    // FullPrint(atest);
    // "..............";
    // FullPrint(CDerivative(taStandard));
    // "--------------";
    // assert3 aStandard eq seq_to_elt([ b`StandardRep[1] : b in BasisH1OX(aStandard`Parent)], lambda) + atest;
    // assert3 atest eq CDerivative(taStandard);

    // FullPrint(aStandard);
    // FullPrint(seq_to_elt([ b`StandardRep[1] : b in BasisH1OX(aStandard`Parent)], lambda) + CDerivative(taStandard));
    // assert3 aStandard eq seq_to_elt([ b`StandardRep[1] : b in BasisH1OX(aStandard`Parent)], lambda) + CDerivative(taStandard);
    // sigma := RefinementOfStandardCover(a`Parent`Curve, a`Parent`Cover);

    Cm1 := Copy(a`Parent);
    Cm1`Power -:= 1;
    // ta1 := PassingToRefinement(taStandard, Cm1, sigma);
    ta1 := MapFromStandard(Cm1)(taStandard);
    ta2 := StandardRep(a)[2];
    ta := ta1 - ta2;
    return lambda, ta;
end function;

intrinsic CoordinateMapH1(a::CChainElt) -> SeqEnum, CChainElt
    {}
    lambda, ta := switch_coord_map_from_stand(CoordinateMapH1Standard, a`Parent`Curve`H, a);
    assert2 a eq seq_to_elt(BasisH1OX(a`Parent), lambda) + CDerivative(ta);
    
    return lambda, ta;
end intrinsic;

intrinsic CoordinateMapH1NX(a::CChainElt) -> SeqEnum, CChainElt
    {}
    lambda, ta := switch_coord_map_from_stand(CoordinateMapNX, a`Parent`Curve`H, a);
    // assert2 a eq seq_to_elt(BasisH1OX(a`Parent), lambda) + CDerivative(ta); // This makes no sense here...
    
    return lambda, ta;
end intrinsic;

/*
Given a in C_0^1(U,OX), check if bar{a} in ker H^1(U,OX) -> H^1(U,OX')
Maybe do another function for the kernel of C?
Test:
X := CreateEllipticCurveOverP1(Rationals(),1,1 : Power := 2);
kx<x> := BaseRing(X`A0inf);
A<y> := X`A0inf;
b1 := (1 + y/x^2 + 1/x); b2 := (1 - y/x^2 - 1/x); c1 := (1+y); c2 := (1-y); U := [* [b1,b2],[c1,c2] *];
C := New(CechChain); C`Cover := U; C`Curve := Copy(X); C`Power := 0; C`Type := "add"; C`Localisation := false;
elm := AssociativeArray();
elm[[-1]] := FractionSetDenum(A, (y+1)/x^2, [b1], [2]);
elm[[-2]] := FractionSetDenum(A, (y+1)*2/x^2, [b2], [1]);
elm[[1]] := FractionSetDenum(A, y*x, [c1], [2]);
elm[[2]] := FractionSetDenum(A, 2*y*x^2 - x, [c2], [0]);
aa := CreateCChainElt(C, elm);
a := CDerivative(aa);
IsCBoundary(a);
InKernel(a); // Obviously, since already a = daa = 0

///////
X := CreateEllipticCurveOverP1(Rationals(),1,1 : Power := 2);
kx<x> := BaseRing(X`A0inf);
A<y> := X`A0inf;
b1 := (1 + y/x^2 + 1/x); b2 := (1 - y/x^2 - 1/x); c1 := (1+y); c2 := (1-y); U := [* [b1,b2],[c1,c2] *];
C := New(CechChain); C`Cover := StandardCover(X); C`Curve := Copy(X); C`Power := 1; C`Type := "add"; C`Localisation := false;
aStandard := A0infToCCElt(y^2 + y/x + 2*(y -x^2), C);
IsCBoundary(aStandard);
C := Copy(C); C`Cover := U;
sigma := RefinementOfStandardCover(X, U);
a := PassingToRefinement(aStandard, C, sigma);
CoordinateMapH1(a);
InKernelH(a);
*/
intrinsic InKernelH(a::CChainElt : red := false) -> BoolElt
    {}
    assert3 a`Parent`Type eq "add";
    if red then
        lambda := CoordinateMapH1(ChangePowerTo(1));
        return &and [ l eq 0 : l in lambda ];
    else
        _, Proj := ChangePower(a`Parent, -1 : ReturnProj := true);
        return InKernel(Proj, A0infToCCElt(StandardRep(a)[1]));
    end if;
end intrinsic;

intrinsic InKernelC(a::CChainElt : red := false) -> BoolElt
    {}
    if red then
        return IsUnitChain(ChangePowerTo(a, 1));
    else
        return IsUnitChain(ChangePower(a, -1));
    end if;
end intrinsic;

/*
X := CreateEllipticCurveOverP1(Rationals(),1,1 : Power := 2);
A<y> := X`A0inf; kx<x> := BaseRing(A);
c1 := (1+y)/2;c2 := (1-y)/2; U := StandardCover(X);

C := New(CechChain); C`Cover := U; C`Curve := X; C`Power := 1; C`Type := "add";
C`Localisation := false;
elm := AssociativeArray();
elm[[-1,1]] := FractionSetDenum(A, -x*(y+1) / 4, [A!1,A!1],  [1,1]);
a := CreateCChainElt(C,  elm);
b1 := (1 + y/x^2 + 1/x); b2 := (1 - y/x^2 - 1/x); d1 := (1+y); d2 := (1-y); V := [* [b1,b2],[d1,d2] *];
W, sigWU, sigWV := CommonRefinement(X, U, V);
b := PassingToRefinement(a, W, sigWU);
IsCBoundary(b);

C0 := New(CechChain); C0`Cover := W; C0`Curve := X; C0`Power := 0; C0`Type := "add";
C0`Localisation := false;
elm := AssociativeArray();
elm[[-1]] := FractionSetDenum(A, (y+1)/x^2, [b1], [2]);
elm[[-2]] := FractionSetDenum(A, (y)*2/x^2, [b2], [1]);
elm[[1]] := FractionSetDenum(A, y*x, [d1], [2]);
elm[[2]] := FractionSetDenum(A, 2*y*x^2 - x, [d2], [0]);
b0 := CreateCChainElt(C0, elm);

c := b + CDerivative(b0);

time LiftingCycleCC(c);
time BetterLiftingCycleCC(c);
time cc := BetterLiftingCycleCC(c);

time IsoToStandardCover(cc);
time CoordinateMapH1(cc);


IsCBoundary(c);
IsCBoundary(ChangingCurve(c,-1)); 
cc := LiftingCycleCC(ChangingCurve(c,-1));

// This in interesting:
time cc := LiftingCycleCC(ChangingCurve(c,-1));
time InKernelH(cc);
time CoordinateMapH1Kernel(cc);
lambda, tc := CoordinateMapH1Kernel(cc - c);
*/
intrinsic CoordinateMapH1Kernel(a::CChainElt) -> SeqEnum, CChainElt
    {}
    assert2 a`Parent`Curve`Power ge 2;
    assert2 a`Parent`Power eq 1;

    _, Proj := ChangePower(a`Parent, -1 : ReturnProj := true);
    lambda, ta := switch_coord_map_from_stand(CoordinateMapKernelStandard, Proj , a);
    assert2 a eq seq_to_elt( BasisKernelH1OX(a`Parent) , lambda) + CDerivative(ta);
    return lambda, ta;
end intrinsic;

intrinsic BetterLiftingCycleCC(a::CChainElt : C := false) -> CChainElt
    {}
    assert IsCBoundary(a); // : "da has to be 0";
    if Type(C) eq BoolElt then
        U := false;
    else
        U := C`Cover;
    end if;
    if a`Parent`Type eq "add" then
        aS := StandardRep(a)[1];
        ta := StandardRep(a)[2];
        aSLift := ChangingCurve(aS, 1);
        CLift := ChangePower(a`Parent, 1 : U := U);
        aLift := MapFromStandard(CLift)(aSLift);

        taLift := ChangingCurve(ta, 1 : U := U);
        dtaLift := CDerivativeWithStandardRep(taLift);

        aaLift := aLift - dtaLift;
        assert2 IsCBoundary(aaLift);
        assert2 CheckStandardRep(aaLift);
        assert2 ChangingCurve(aaLift, -1) eq a;
        if Type(C) eq CechChain then
            assert C eq aaLift`Parent;
            aaLift`Parent :=  C;
        end if;
        return aaLift;
    else
        error "this does not work right now";
    end if;
end intrinsic;

intrinsic BetterLiftingCycleCCSeq(~S::[CChainElt] : C := 0)
    {}
    S := [ BetterLiftingCycleCC(a : C := C) : a in S];
end intrinsic;

intrinsic BetterLiftingCycleCCSeq(S::[CChainElt] : C := 0) -> SeqEnum[CChainElt]
    {}
    return [ BetterLiftingCycleCC(a : C := C) : a in S];
end intrinsic;

/*
Given:
    - C = C^1(U,OX^*), where X = (y^2 = x^3 + ax + b)^n
Calculate
    - A basis B of H^1(U,OX^*) -> H^1(U,OXred^*)
Note:
    - This seems to work, but take too long. Look where I do unneccesary calculations
Test:
X := CreateEllipticCurveOverP1(Rationals(), 1,1 : Power := 3);
A<y> := X`A0inf; kx<x> := BaseRing(A);
b1 := (1 + y/x^2 + 1/x); b2 := (1 - y/x^2 - 1/x); d1 := (1+y); d2 := (1-y); U := [* [b1,b2],[d1,d2] *];
C := New(CechChain); C`Cover := U; C`Curve := Copy(X); C`Power := 1; C`Type := "mult";
C`Localisation := false;

B := BasisOfKernelOXComplete(C);
*/
intrinsic BasisOfKernelOXComplete(C::CechChain) -> SeqEnum[CChainElt]
    {}
    assert C`Power eq 1;
    assert C`Type eq "mult";

    Cadd := Copy(C);
    Cadd`Type := "add";

    X := C`Curve;
    n := X`Power;
    Xred := ChangePower(X, -n + 1);

    B := [];
    for i in [2..n] do
    // in every set, B is a basis of H^1(OXi) -> H^1(OXred)
        Ci := ChangePower(Cadd, i - n);
        BetterLiftingCycleCCSeq(~B : C := Ci );
        B := B cat BasisKernelH1OX(Ci);
    end for;
    assert3 &and[ IsUnitChain(ChangingCurve(b, -n + 1)) : b in B ];
    return B;
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                     Extended Binomial                          //
//                                                                //
////////////////////////////////////////////////////////////////////


// Calculate the list [ a^i : a^i ne 0], and save it in a
intrinsic CalculatePowers(~a::CChainElt : UseStandardRep := true)
    {}
    assert2 InNX(a);
    if not HasAttribute(a, "Powers") then
        if  UseStandardRep and a`Parent`Power eq 1 and IsUnitChain(StandardRep(a)[2]) then
            num := StandardRep(a)[1]`Element[[-1,1]]`Numerator;
            C := a`Parent;
            X := C`Curve;
            Pow := [];
            pow := Copy(StandardRep(a)[1]);
            while pow`Element[[-1,1]]`Numerator ne 0 do
                Append(~Pow, MapFromStandard(C)(Copy(pow)));
                pow`Element[[-1,1]]`Numerator *:= num;
            end while;
            a`Powers := Pow;
            assert2 &and[CheckStandardRep(p) : p in Pow];
        else
        // elif (not UseStandardRep and a`Parent`Power eq 1) or (a`Parent`Power le 1) then
            Pow := [];
            b := Copy(a);
            unit := UnitChain(a);
            while b ne unit do
                Append(~Pow, b);
                b *:= a;
            end while;
            a`Powers := Pow;
        // else
        //     error "wrong power of a";
        end if;
    end if;
end intrinsic;

/*
Given an additive a and lambda in k, calculate ta, such that (1 + a)^lambda = 1 + ta
X := CreateEllipticCurveOverP1(Rationals(), 1,1 : Power := 3);
A<y> := X`A0inf; kx<x> := BaseRing(A);
b1 := (1 + y/x^2 + 1/x); b2 := (1 - y/x^2 - 1/x); d1 := (1+y); d2 := (1-y); U := [* [b1,b2],[d1,d2] *];
C := New(CechChain); C`Cover := U; C`Curve := Copy(X); C`Power := 1; C`Type := "mult";
C`Localisation := false;

B := BasisOfKernelOXComplete(C);
a := B[1];
ExtendedBinomialAdd(a, Rationals()!3);
ExtendedBinomialAdd(a, Rationals()!-1/2);
*/
intrinsic ExtendedBinomialAdd(a::CChainElt, lambda:: FldElt : UseStandardRep := true) -> CChainElt
    {}
    assert a`Parent`Type eq "add";
    if IsUnitChain(a) then
        return a;
    end if;

    CalculatePowers(~a : UseStandardRep := UseStandardRep);
    ret := &+[ ExtendedBinomial(lambda, i)* a`Powers[i] : i in [1..#a`Powers] ];
    if a`Parent`Power eq 1 and UseStandardRep then
        StandardRep(~ret);
        assert3 CheckStandardRep(ret);
    end if;
    return ret;
end intrinsic;

/*
Given a,b calculate c such that (1 + a)*(1 + b) = 1 + c
Of course, c = a + b + a*b
*/
intrinsic MultiplicationByAddition(a::CChainElt, b::CChainElt : UseStandardRep := true) -> CChainElt
    {}
    assert3 a`Parent`Type eq "add";
    assert3 b`Parent`Type eq "add";

    if not UseStandardRep then
        return a + b + a*b;
    end if;

    if (a`Parent`Power eq 0) and (b`Parent`Power eq 0) then
        keys := Keys(a`Element);
        elm := AssociativeArray();
        for key in keys do
            elm[key] := a`Element[key] + b`Element[key] + (a`Element[key]*b`Element[key]);
        end for;
        c := CreateCChainElt(a`Parent, elm);
    elif (a`Parent`Power eq 1) and (b`Parent`Power eq 1) then
        if (IsUnitChain(StandardRep(a)[2]) and IsUnitChain(StandardRep(b)[2])) then
            ab := Copy(StandardRep(a)[1]);
            ab`Element[[-1,1]]`Numerator *:= b`Element[[-1,1]]`Numerator;
            cS := StandardRep(a)[1] + StandardRep(b)[1] + ab;
            c := MapFromStandard(a)(cS);
            assert3 CheckStandardRep(c);
        else
            return a + b + a*b;
        end if;
    else
        error "p of a and b do not fit";
    end if;
    return c;
end intrinsic;

// return b, such that (1 + a)^-1 = 1 + b
intrinsic InversionByAddition(a::CChainElt : UseStandardRep := true) -> CChainElt
    {}
    return ExtendedBinomialAdd(a, a`Parent`Curve`BaseField!-1 : UseStandardRep := UseStandardRep);
end intrinsic;

/*
Given:
    - B a family in C_0^1(U, N_X)
    - lambda in k^#B
Calculate Prod_{b in B} (1 + b)^\lambda[b] - 1
Test:
X := CreateEllipticCurveOverP1(Rationals(), 1,1 : Power := 2);
A<y> := X`A0inf; kx<x> := BaseRing(A);
b1 := (1 + y/x^2 + 1/x); b2 := (1 - y/x^2 - 1/x); d1 := (1+y); d2 := (1-y); U := [* [b1,b2],[d1,d2] *];
C := New(CechChain); C`Cover := U; C`Curve := Copy(X); C`Power := 1; C`Type := "mult";
C`Localisation := false;

B := BasisOfKernelOXComplete(C);
lambda := [1/2,3/2,1,1,2,3,4,-5/6];
LinearCombinationByAddition(lambda, B);
*/
intrinsic LinearCombinationByAddition(lambda::[FldElt], B::[CChainElt]) -> CChainElt
    {}
    assert #B eq #lambda;
    ret := ExtendedBinomialAdd(B[1], lambda[1]);
    for i in [2..#lambda] do
        // ret;
        ret := MultiplicationByAddition(ret, ExtendedBinomialAdd(B[i], lambda[i]));
    end for;
    assert3 CheckStandardRep(ret);
    return ret;
end intrinsic;

// This is done by ExtendeddBinomialAdd
// intrinsic LinearCombinationByAddition(lambda::FldElt, a::CChainElt) -> CChainElt
//     {}
//     return LinearCombinationByAddition( [lambda], [a]);
// end intrinsic;


intrinsic InNX(a::CChainElt) -> BoolElt
    {}
    assert2 a`Parent`Type eq "add";
    I0inf := ChangePowerTo(a`Parent`Curve, 1)`I0inf;
    P0inf := a`Parent`Curve`P0inf;
    return &and[ P0inf!(a`Element[key]`Numerator) in I0inf : key in Keys(a`Element) ];
end intrinsic;

/*
Given:
    - a in the kernel of C_0^1(U, OX*) -> C_0^1(U, OXred*)
    - B = BasisOfKernelOXComplete(a`Parent) (implicit)
Return
    - B
    - lambda in k^#B, ta in C^0(U, SO^*) such that:
        . a = Prod_{b in B} (1 + b)^lambda[b]*d(ta)
Test:
X := CreateEllipticCurveOverP1(Rationals(),1,1 : Power := 3);
A<y> := X`A0inf;
kx<x> := BaseRing(A);

b1 := (1 + y/x^2 + 1/x); b2 := (1 - y/x^2 - 1/x); d1 := (1+y); d2 := (1-y); U := [* [b1,b2],[d1,d2] *];
C := New(CechChain); C`Cover := U; C`Curve := X; C`Power := 1; C`Type := "mult"; C`Localisation := false;

B := BasisOfKernelOXComplete(C);

SetSeed(3347);
lambda_gen := [ Rationals()!Random([-7..7]) : _ in [1..#B] ];
lambda_gen;
a := OXToOXS( LinearCombinationByAddition(lambda_gen, B));
InKernelC(a);
InKernelC(a : red := true);

lambda, BB, ta :=  CoordinatesKernelComplete(a);
lambda eq lambda_gen;
&and[ B[i] eq BB[i] : i in [1..#B] ];
IsUnitChain(ta); // This is why this is a boring test, I need something where this is not 0...

// More interesting example

C0 := New(CechChain); C0`Cover := U; C0`Curve := X; C0`Power := 0; C0`Type := "add"; C0`Localisation := false;
r := y^2 - x^3 - x - 1;
rinf := r / x^4;
elm := AssociativeArray();
elm[[-1]] := FractionSetDenum(A, rinf^2*(1 + 1/x), [b1], [2]);
elm[[-2]] := FractionSetDenum(A, -rinf^2, [b2], [1]);
elm[[1]] := FractionSetDenum(A, x*r^2, [d1], [0]);
elm[[2]] := FractionSetDenum(A, 2*r^2, [d2], [1]);
as := CreateCChainElt(C0, elm : check_numerators := true);
assert InNX(as);

das := OXToOXS(CDerivative(as)); // Why does this take so long?
das eq CDerivative(OXToOXS(as));

InKernelC( das );

anew := a*das;
a eq anew;
InKernelC(anew : red := true);
lambdanew, BBnew, tanew :=  CoordinatesKernelComplete(anew);
lambdanew eq lambda;
&and[ BB[i] eq BBnew[i] : i in [1..#B] ];
IsUnitChain(tanew);

anew eq OXToOXS( LinearCombinationByAddition(lambda, BBnew))*CDerivative(OXToOXS(tanew));
*/
intrinsic CoordinatesKernelComplete(a::CChainElt) -> SeqEnum[FldElt], SeqEnum[CChainElt], CChainElt
    {}
    C := a`Parent;
    X := C`Curve;
    n := X`Power;
    k := X`BaseField;

    assert InKernelC(a : red := true);

    aX := OXSToOX(a);
    assert3 InKernelC(aX : red := true); 
    assert2 InNX(aX); // should be the same
    CX := aX`Parent;

    U := Cover(a);

    lambda := [];
    B := [];
    ta := UnitChain(ChangePowerTo(ChangeP(CX, -1), 1));
    // dta := CDerivative(ta); // Removed this, I this this does not work...
    // In each step, we should have (1 + aXi) = Prod_B (1 + b)^lambda[b] * d (1 + ta)
    // note: in general we do not have d(1+ta) = 1 + d(ta)...
    // dta is NOT just d(ta), but satisfies 1 + dta = d(1 + ta)...
    // Note that d in C(OX^*) is a homomorphism, thus d( (1 + ta)*(1 + tb) ) = (1 + dta)*(1 + dtb)


    for i in [2..n] do
        CXi := ChangePowerTo(CX, i);
        Ui := lift_cover(U, CXi`Curve`A0inf, CXi`Curve`P0inf); // lifting down.....
        CXi`Cover := Ui;

        aXi := ChangePowerTo(aX, i : U := Ui);
        BetterLiftingCycleCCSeq(~B : C := CXi);
        ta := ChangePower(ta, 1 : U := Ui);

        // dta := BetterLiftingCycleCC(dta : C := CXi);
        // assert3 OXToOXS(CDerivative(ta)) eq OXToOXS(dta);

        if B ne [] then
            b1 := InversionByAddition(LinearCombinationByAddition(lambda, B));
            b2 := InversionByAddition( OXSToOX(CDerivative(OXToOXS(ta))) : UseStandardRep := false);
            b3 := MultiplicationByAddition(aXi, b1 : UseStandardRep := false);
            b := MultiplicationByAddition(b3, b2 : UseStandardRep := false);
            // b := MultiplicationByAddition(MultiplicationByAddition(aXi, InversionByAddition(LinearCombinationByAddition(lambda, B))), InversionByAddition(dta));
        // 1 + b = (1 + aX) / Prod_B (1 +  B[i])^\lambda[i] / d(1 + ta) 
        else
            b := ChangePowerTo(aX, i : U := Ui);
        end if;

        // does not work...
        // if reduce then
        //     bs := OXToOXS(b);
        //     bss := MakeKernelInC(ReduceH1(bs), EC);
        //     b := OXSToOX(bss);
        //     U := Cover(b);
        // end if;

        // assert2 InKernelC(b);
        lambda_i, tai := CoordinateMapH1Kernel(b);
        ta := MultiplicationByAddition(ta, tai);
        // dta := MultiplicationByAddition(dta, CDerivative(tai));
        // assert2 OXToOXS(dta) eq CDerivative(OXToOXS(ta));
        // assert2 IsUnitChain(tai); // I think this does not have to be true...

        lambda cat:= lambda_i;
        B cat:= BasisKernelH1OX(CXi);
        assert2 aXi eq MultiplicationByAddition( LinearCombinationByAddition(lambda, B), OXSToOX(CDerivative(OXToOXS(ta))) : UseStandardRep := false);
    end for;
    assert a eq OXToOXS( LinearCombinationByAddition(lambda, B))*CDerivative(OXToOXS(ta));

    return lambda, B, ta;
end intrinsic;

// This does not work!!!
intrinsic CoordinatesKernelCompleteReduce(a::CChainElt, EC::EllipticCurveWithData) -> SeqEnum[FldElt]
    {}
    C := a`Parent;
    X := C`Curve;
    n := X`Power;
    k := X`BaseField;

    assert InKernelC(a : red := true);

    aX := OXSToOX(a);
    assert3 InKernelC(aX : red := true); 
    assert2 InNX(aX); // should be the same
    CX := aX`Parent;

    U := Cover(a);

    lambda := [];
    B := [];


    for i in [2..n] do
        CXi := ChangePowerTo(CX, i);
        Ui := lift_cover(U, CXi`Curve`A0inf, CXi`Curve`P0inf); // lifting down.....
        CXi`Cover := Ui;

        aXi := ChangePowerTo(aX, i : U := Ui);
        BetterLiftingCycleCCSeq(~B : C := CXi);

        // dta := BetterLiftingCycleCC(dta : C := CXi);
        // assert3 OXToOXS(CDerivative(ta)) eq OXToOXS(dta);

        if B ne [] then
            b1 := InversionByAddition(LinearCombinationByAddition(lambda, B));
            b := MultiplicationByAddition(aXi, b1 : UseStandardRep := false);
            bs := OXToOXS(b);
            bss := MakeKernelInC(ReduceH1(bs), EC);
            assert3 InKernelC(bss : red := true);
            b := OXSToOX(bss);
            assert2 InKernelC(b : red := true);
        else
            b := ChangePowerTo(aX, i : U := Ui);
        end if;

        // does not work...
        // if reduce then
        //     bs := OXToOXS(b);
        //     bss := MakeKernelInC(ReduceH1(bs), EC);
        //     b := OXSToOX(bss);
        //     U := Cover(b);
        // end if;

        lambda_i, _ := CoordinateMapH1Kernel(b);
        lambda cat:= lambda_i;
        B cat:= BasisKernelH1OX(CXi);
    end for;

    return lambda;
end intrinsic;

intrinsic RandomC0Element(C::CechChain : MaxDenominatorDegree := 2, MaxDegree := 4, MaxNumDenom := 5) -> CChainElt
    {}
    X := C`Curve;
    k := X`BaseField;
    elm := AssociativeArray();
    U := C`Cover;
    A := X`A0inf;
    r0 := A!1;
    rinf := A!1;
    if C`Type eq "mult" then
        XX := ChangePowerTo(X, 1);
        r0 := Representative(Generators(XX`I0inf));
        r0 := A!X`P0inf!r0;
        rinf := r0 / BaseRing(A).1^4;
    end if;
    for key in KeysOfCover(U,1) do
        tau := Maximum(key) gt 0 select 1 else -1;
        r := Maximum(key) gt 0 select r0 else rinf;
        yy := Maximum(key) gt 0 select A.1 else A.1/BaseRing(A).1^2;
        if IsFinite(k) then
            p1 := r*seq_to_elt([Random(k) : _ in [0..MaxDegree]], [BaseRing(A).1^(tau*i) : i in [0..MaxDegree] ]);
            p2 := r*seq_to_elt([Random(k) : _ in [0..MaxDegree]], [BaseRing(A).1^(tau*i) : i in [0..MaxDegree] ]);
        else
            require Characteristic(k) eq 0 : "For Infinite fields, the characteristic hat to be 0";
            p1 := r*seq_to_elt([Random([-MaxNumDenom..MaxNumDenom]) / Random([-MaxNumDenom..-1] cat [1..MaxNumDenom]) : _ in [0..MaxDegree]], [BaseRing(A).1^(tau*i) : i in [0..MaxDegree] ]);
            p2 := r*seq_to_elt([Random([-MaxNumDenom..MaxNumDenom]) / Random([-MaxNumDenom..-1] cat [1..MaxNumDenom]) : _ in [0..MaxDegree]], [BaseRing(A).1^(tau*i) : i in [0..MaxDegree] ]);
        end if;
        p := p1 + yy*p2;
        elm[key] := FractionSetDenum(A, p, GetDenominators(U, key), [Random([0..MaxDenominatorDegree])]);
    end for;
    C0 := ChangePTo(C, 0);
    C0`Type := "add";
    a := CreateCChainElt(C0, elm : check_numerators := true);

    if C`Type eq "mult" then
        a := OXToOXS(a);
    end if;
    return a;    
end intrinsic;


intrinsic IntoCommonRefinement(a::CChainElt, b::CChainElt) -> CChainElt, CChainElt
    {}
    U, sigmaa, sigmab := CommonRefinement(a`Parent`Curve, Cover(a), Cover(b));
    aa := PassingToRefinement(a, U, sigmaa);
    bb := PassingToRefinement(b, U, sigmab);
    return aa, bb;
end intrinsic;

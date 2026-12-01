/*
Notes:
	- I do knowthat RingOfFractions exists, it just does not do what I want it to do (I think...)
TODO:
	- Double fractions
		. I think for now I will forego double fraction
	- Number to fraction Problems with doeble fractions...
	- Checks in creation of a fraction?
	- Many more checks...
	- All the comments..
	- Clean the functions up (AI?)
	- Coercions (for now a wrong implementation, which basically always returns true, necessary for [a]...)
*/


////////////////////////////////////////////////////////////////////
//                                                                //  
//                       Konstantin Meiwald                       //
//                                                                // 
////////////////////////////////////////////////////////////////////

////////////////////////////////////////////////////////////////////
//                                                                //
//                        Helper Functions                        //
//                                                                // 
////////////////////////////////////////////////////////////////////


////////////////////////////////////////////////////////////////////
//                                                                //
//                     Attribute declarations                     //
//                                                                // 
////////////////////////////////////////////////////////////////////


declare type RngFracSetDenom[FractionElt];

declare attributes RngFracSetDenom:
	BaseRing;

declare attributes FractionElt:
	Parent,
	Numerator,
	Denominators,
	Powers,
	InvNumerator,
	InvPowers;

////////////////////////////////////////////////////////////////////
//                                                                //
//                       Creation functions                       //
//                                                                //
////////////////////////////////////////////////////////////////////

intrinsic RingOfFractionsSetDenom(R::Rng) -> RngFracSetDenom
	{The ring of fractions over R.}
	ROF := New(RngFracSetDenom);
	ROF`BaseRing := R;
	return ROF;
end intrinsic;

intrinsic Copy(R::RngFracSetDenom) -> RngFracSetDenom
	{}
	if Type(R`BaseRing) eq RngFracSetDenom then
		return RingOfFractionsSetDenom(Copy(R`BaseRing));
	else
		return RingOfFractionsSetDenom(R`BaseRing);
	end if;
end intrinsic;

intrinsic FractionSetDenum(	R::RngFracSetDenom, Num::RngElt, Denom::SeqEnum, Pow::SeqEnum : check_inverse := true) -> FractionElt
	{We dont have to declare the inverse.} // TODO....
	f := New(FractionElt);
	f`Parent := Copy(R);
	require Num in R`BaseRing : "The numerator has to be in the base ring";
	f`Numerator := Num;
	require &and[d in R`BaseRing : d in Denom] : "The demominators have to be in the base ring";
	require &and[p in Integers() : p in Pow] : "The powers have to be integers"; 
	f`Denominators := Denom; // Checks?
	f`Powers := Pow; // Checks ?
	assert #Denom eq #Pow;

	// if f`Numerator eq R`BaseRing!0 then
	// 	for i in [1..#f`Powers] do
	// 		f`Powers[i] := 0;
	// 	end for;
	// end if;

	// for i in [1..#f`Denominators] do
	// 	if f`Denominators[i] eq R`BaseRing!1 then
	// 		f`Powers[i] := 0;
	// 	end if;
	// end for;

	return f;
end intrinsic;

// just give the base ring instead of the ring of fractions...
intrinsic FractionSetDenum(	R::Rng, Num::RngElt, Denom::SeqEnum, Pow::SeqEnum : check_inverse := true) -> FractionElt
	{We dont have to declare the inverse.} // TODO....
	return FractionSetDenum(RingOfFractionsSetDenom(R), Num, Denom, Pow);
	/*
	f := New(FractionElt);
	f`Parent := RingOfFractionsSetDenom(R);
	require Num in R : "The numerator has to be in the base ring of R";
	f`Numerator := Num;
	f`Denominators := Denom; // Checks?
	f`Powers := Pow; // Checks ?
	return f;
	*/
end intrinsic;

// Copy for fractions at the end

intrinsic NumberToFraction( a::RngElt ) -> FractionElt
	{}
	return FractionSetDenum( RingOfFractionsSetDenom(Parent(a)), a, [], [] );
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                           Printing and Parents                 //
//                                                                //
////////////////////////////////////////////////////////////////////

intrinsic Parent(a::FractionElt) -> RngFracSetDenom
	{}
	return a`Parent;
end intrinsic;

intrinsic BaseRing(a::FractionElt) -> Rng
	{}
	return a`Parent`BaseRing;
end intrinsic;

intrinsic Print(R::RngFracSetDenom)
	{}
	printf "The ring of fractions over %o", R`BaseRing;
end intrinsic;

/*
given a fraction a, check if a has a stored inverse
*/
function inverse_stored(a);
	// return HasAttribute(a, "InvNumerator");
	return IsAssigned(a, "InvNumerator");
end function;

intrinsic InverseStored(a::FractionElt) -> BoolElt
	{}
	return HasAttribute(a, "InvNumerator");
end intrinsic;

// ChatGPT
intrinsic DenumMerge(denum1::SeqEnum, denum2::SeqEnum, pow::SeqEnum) -> BoolElt, SeqEnum, SeqEnum
	{}
    // 1. Check subset
    is_subset := &and[elem in denum1 : elem in denum2];

    // 2. denum as before, but also record the added elements
    denum_added := [x : x in denum2 | not x in denum1];
    denum := denum1 cat denum_added;

    // 3. Build outpow
    outpow := [0 : i in [1..#denum]];
    for i in [1..#denum2] do
        x := denum2[i];
        j := Index(denum, x); // Find index where x appears in denum
        if j ne 0 then // x is in denum
            outpow[j] := pow[i];
        end if;
    end for;

    return is_subset, denum_added, outpow;
end intrinsic;


intrinsic ShortStgForCech(a::FractionElt, denums::SeqEnum, type::MonStgElt : full := false) -> MonStgElt
	{}
	is_subset, denum_added, outpow := DenumMerge(denums, a`Denominators, a`Powers);
	numstr := Sprint(a`Numerator);
	if not full and #numstr ge 20 then
		numstr := numstr[1..17] cat "...";
	end if;
	numstr := PadToLength(numstr, 20);
	stg := "Num: " cat numstr;
	if not is_subset then
		stg cat:= ", Extra Denoms: " cat ListToSting(denum_added);
	end if;
	stg cat:= ", Powers: " cat PadToLength(ListToSting(outpow : short := true),5);
	if type eq "mult" then
		stg cat:= ", Inv Stored: " cat PadToLength(Sprint(inverse_stored(a)),5);
	end if;
	return stg;
end intrinsic;


intrinsic Print(a::FractionElt)
	{}
	// Parent(a);
	numstr := Sprint(a`Numerator);
	if #numstr ge 20 then
		numstr := numstr[1..19] cat "...";
	end if;
	// printf "Numerator: %o, Denominators: %o, Powers: %o, Invsere Stored: %o", numstr, ListToSting(a`Denominators), a`Powers, Sprint(inverse_stored(a));
	printf "Numerator: %o, Denominators: %o, Powers: %o, Inverse Stored: %o", numstr, ListToSting(a`Denominators), a`Powers, inverse_stored(a);
end intrinsic;

intrinsic FullPrint(a::FractionElt)
	{}
	// Parent(a);
	numstr := Sprint(a`Numerator);
	printf "Numerator: %o, Denominators: %o, Powers: %o, Inverse Stored: %o", numstr, ListToSting(a`Denominators), a`Powers, inverse_stored(a);
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                          Comparing                             //
//                                                                //
////////////////////////////////////////////////////////////////////

/*
given a fraction a, returns the total denominator
The output type does not work with double fractions...
*/
intrinsic TotalDenominator(a::FractionElt) -> RngElt
	{}
	if a`Denominators eq [] then
		return a`Parent`BaseRing!1;
	else
		return &* [ a`Denominators[i]^(Integers()!a`Powers[i]) : i in [1..#a`Denominators] ];
	end if;
end intrinsic;

intrinsic 'eq' (R1::RngFracSetDenom, R2::RngFracSetDenom) -> BoolElt
	{}
	return CompareRings(R1`BaseRing, R2`BaseRing);
end intrinsic;
/*
given two fractions a,b check if a = b as fractions
// Check if the Parents are equal???
*/
intrinsic 'eq' (a::FractionElt, b::FractionElt) -> BoolElt
	{}
	require Parent(a) eq Parent(b) : "Parent don't match";
	return (a`Numerator*TotalDenominator(b) eq b`Numerator*TotalDenominator(a));
end intrinsic;

intrinsic 'eq' (a::FractionElt, b::RngElt) -> BoolElt
	{}
	return a eq NumberToFraction(b);
end intrinsic;

intrinsic 'eq' (a::RngElt, b::FractionElt) -> BoolElt
	{}
	return b eq NumberToFraction(a);
end intrinsic;

intrinsic 'in' (a::FractionElt, R::RngFracSetDenom) -> BoolElt
	{}
	return Parent(a) eq R;
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                          Coersing                              //
//                                                                //
////////////////////////////////////////////////////////////////////

// TODO !!!!
// This is of course wrong, but necessary for sequences to work!!!

intrinsic IsCoercible(R::RngFracSetDenom, a::FractionElt) -> BoolElt, FractionElt
	{}
	return true, a;
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                          Multiplication                        //
//                                                                //
////////////////////////////////////////////////////////////////////

/*
given a fraction a, return the inverse (if the inverse is stored)
*/
function mult_inverse_fraction(a)
	if inverse_stored(a) then
		return FractionSetDenum(Parent(a), a`InvNumerator, a`Denominators, a`InvPowers, a`Numerator, a`Powers);
	else
		error "No inverse stored!";
	end if;
end function;

/*
Does the same thing as mult_inverse_fraction, but returns the inverse without a as stored inverse...
*/
function mult_inverse_fraction_without_inverse(a)
	if inverse_stored(a) then
		return FractionSetDenum(Parent(a), a`InvNumerator, a`Denominators, a`InvPowers);
	else
		error "No inverse stored!";
	end if;
end function;

intrinsic MultInverseWithoutInverse(a::FractionElt) -> FractionElt
	{}
	return mult_inverse_fraction_without_inverse(a);
end intrinsic;

/*
given fractions a,b, return a*b. If both a and b have an inverse stored, then a*b also should have
*/
intrinsic '*'(a::FractionElt, b::FractionElt) -> FractionElt
	{}
	require a`Parent eq b`Parent : "Parent have to be the same";
	num := a`Numerator * b`Numerator;
	denom := a`Denominators;
	pow := a`Powers;
	for i in [1..#b`Denominators] do
		pos := Index(a`Denominators, b`Denominators[i]);
		if pos eq 0 then
			Append(~denom, b`Denominators[i]);
			Append(~pow, b`Powers[i]);
		else;
			pow[pos] := pow[pos] + b`Powers[i];
		end if;
	end for;
	// ret := rec< fraction | Numerator := num, Denominators := denom, Powers := pow >;
	ret := FractionSetDenum(a`Parent, num, denom, pow);
	if inverse_stored(a) and inverse_stored(b) then
		mult_inv := mult_inverse_fraction_without_inverse(a)*mult_inverse_fraction_without_inverse(b);
		assert2 denom eq mult_inv`Denominators;
		ret`InvNumerator := mult_inv`Numerator;
		ret`InvPowers := mult_inv`Powers;
	end if;
	return ret;
end intrinsic;

/*
Extend the Multiplication to numbers
*/

intrinsic '*'(a::RngElt, b::FractionElt) -> FractionElt
	{}
	return NumberToFraction(a)*b;
end intrinsic;

intrinsic '*'(a::FractionElt, b::RngElt) -> FractionElt
	{}
	return a*NumberToFraction(b);
end intrinsic;


////////////////////////////////////////////////////////////////////
//                                                                //
//                          Addition                              //
//                                                                //
////////////////////////////////////////////////////////////////////

/*
Given to lists num1, num2, return a list which has the elements of num1 \cup num2 (with dublicates, if denom1 has them)

By ChatGPT, because why not
*/
function combine_denominators(denom1,denom2)
	// return SetToSequence(SequenceToSet(denom1 cat denom2));
	result := denom1;
    for d in denom2 do
        if not d in denom1 then
            Append(~result, d);
        end if;
    end for;
    return result;
end function;

/*
Given a fraction a and a set denum of Denominators, expand the denominators of a such that they include denum...
If a`Denominators is not a subset of denom, then we expand denom...
*/
intrinsic ExpandDenominators(a::FractionElt, denom::SeqEnum) -> FractionElt
	{}
	if not( IsSubsetSet(a`Denominators, denom)) then
		denom := combine_denominators(denom,a`Denominators);
	end if;
	pow := [0 : i in [1..#denom]];
	for i in [1..#a`Denominators] do
		pos := Index(denom,a`Denominators[i]);
		if pos ne 0 then
			pow[pos] +:= a`Powers[i];
		else 
			error "The Denominators of a are not all in denom (this error should not be shown)";
		end if;
	end for;
	ret := FractionSetDenum(a`Parent, a`Numerator, denom, pow );
	if inverse_stored(a) then
		inv := ExpandDenominators(mult_inverse_fraction_without_inverse(a),denom);
		ret`InvNumerator := inv`Numerator;
		ret`InvPowers := inv`Powers;
	end if;
	assert2 a eq ret;
	return ret;
end intrinsic;

/*
given a fraction a and a seq denom of Denominators, such that denum subset a`Denominators, consolidate all denominators of a in denom into a single denominator
Test:
a := FractionSetDenum(Integers(), 3, [2,3,4,5,6], [1,2,1,3,1]);
denoms :=  [4,3];
ConsolidateDenominators(a,denoms);
*/
intrinsic ConsolidateDenominators(a::FractionElt, denoms::SeqEnum) -> FractionElt
	{}
	require IsSubsetSet(denoms, a`Denominators) : "denoms has to be a subset of a`Denominators";
	aa := Copy(a);
	pos_list := [Position(aa`Denominators, d) : d in denoms];
	r := IntMaximum( [ aa`Powers[p] : p in pos_list ] );
	for p in pos_list do
		aa`Numerator *:= aa`Denominators[p]^(r - aa`Powers[p]);
	end for;
	aa`Denominators := RemovePositions(aa`Denominators, pos_list);
	aa`Powers := RemovePositions(aa`Powers, pos_list);
	Append(~aa`Denominators, &*denoms);
	Append(~aa`Powers, r);
	assert2 a eq aa;
	return aa;
end intrinsic;

/*
given fractions a,b, return a + b

Note: This never stores the inverse!
*/
intrinsic '+'(a::FractionElt, b::FractionElt) -> FractionElt
	{}
	require a`Parent eq b`Parent : "Parent have to be the same";
	denom := combine_denominators(a`Denominators,b`Denominators);
	aa := ExpandDenominators(a,denom);
	bb := ExpandDenominators(b,denom);
	pow := [ 0 : i in [1..#denom]];
	for i in [1..#denom] do
		m := Maximum(aa`Powers[i], bb`Powers[i]);
		pow[i] := m;
		aa`Numerator := aa`Numerator*denom[i]^(m - aa`Powers[i]);
		bb`Numerator := bb`Numerator*denom[i]^(m - bb`Powers[i]);
	end for;
	num := aa`Numerator + bb`Numerator;
	return FractionSetDenum( a`Parent, num, denom, pow  );
end intrinsic;

intrinsic '+'(a::RngElt, b::FractionElt) -> FractionElt
	{}
	return NumberToFraction(a)+b;
end intrinsic;

intrinsic '+'(a::FractionElt, b::RngElt) -> FractionElt
	{}
	return a+NumberToFraction(b);
end intrinsic;


////////////////////////////////////////////////////////////////////
//                                                                //
//                          Creating Fractions with inverse       //
//                                                                //
////////////////////////////////////////////////////////////////////

/*
if type = "add", add the fractions, else multiply them
*/
intrinsic CombineFractions(Type::MonStgElt, a::FractionElt, b::FractionElt) -> FractionElt
	{}
	if Type eq "add" then
		return a + b;
	else
		return a*b;
	end if;
end intrinsic;

/*
Given a fraction a, it type = "add", return -1, if type = "mult", return a^-1
*/
intrinsic InverseFraction(Type::MonStgElt, a::FractionElt) -> FractionElt
	{}
	if Type eq "add" then
		return a`Parent`BaseRing!(-1)*a;
		// easier to write than to do the inverse by hand..
	else
		return mult_inverse_fraction(a);
	end if;
end intrinsic;

intrinsic '-'(a::FractionElt) -> FractionElt
	{}
	return a`Parent`BaseRing!(-1)*a;
end intrinsic;

intrinsic '-' (a::FractionElt, b::FractionElt) -> FractionElt
	{}
	return a + -b;
end intrinsic;

intrinsic '-' (a::RngElt, b::FractionElt) -> FractionElt
	{}
	return NumberToFraction(a) + -b;
end intrinsic;

intrinsic '-' (a::FractionElt, b::RngElt) -> FractionElt
	{}
	return a + - NumberToFraction(b);
end intrinsic;


////////////////////////////////////////////////////////////////////
//                                                                //
//                          Creating Fractions with inverse       //
//                                                                //
////////////////////////////////////////////////////////////////////

function test_inverse(a)
	if inverse_stored(a) then
		return a*mult_inverse_fraction_without_inverse(a) eq a`Parent`BaseRing!1;
	else
		error "no inverse stored";
	end if;
end function;

intrinsic TestInverse(a::FractionElt) -> BoolElt
	{}
	return test_inverse(a);
end intrinsic;

intrinsic FractionSetDenum(	R::RngFracSetDenom, Num::RngElt, Denom::SeqEnum, Pow::SeqEnum, InvNum::RngElt, InvPow::SeqEnum : check_inverse := true) -> FractionElt
	{} // TODO....
	/*
	f := New(FractionElt);
	f`Parent := R;
	require Num in R`BaseRing : "The numerator has to be in the base ring of R";
	f`Numerator := Num;
	f`Denominators := Denom; // Checks?
	f`Powers := Pow; // Checks ?
	*/
	f := FractionSetDenum( R, Num, Denom, Pow);
	require InvNum in R`BaseRing : "The inverse numerator has to be in the base ring of R";
	f`InvNumerator := InvNum;
	f`InvPowers := InvPow;
	require &and[p in Integers() : p in InvPow] : "The inverse powers have to be integers"; 
	if check_inverse then
		require test_inverse(f) : "The inverse is wrong!";
	end if;
	return f;
end intrinsic;

intrinsic FractionSetDenum(	R::Rng, Num::RngElt, Denom::SeqEnum, Pow::SeqEnum, InvNum::RngElt, InvPow::SeqEnum : check_inverse := true) -> FractionElt
	{}
	return FractionSetDenum(RingOfFractionsSetDenom(R), Num, Denom, Pow, InvNum, InvPow : check_inverse := true);
end intrinsic;


intrinsic Copy( a::FractionElt : check_inverse := true ) -> FractionElt
	{}
	if inverse_stored(a) then
		return FractionSetDenum(a`Parent, a`Numerator, a`Denominators, a`Powers, a`InvNumerator, a`InvPowers : check_inverse := check_inverse);
	else
		return FractionSetDenum(a`Parent, a`Numerator, a`Denominators, a`Powers);
	end if;
end intrinsic;


////////////////////////////////////////////////////////////////////
//                                                                //
//                          Creating Uni Fraction                 //
//                                                                //
////////////////////////////////////////////////////////////////////

/*
If Type = "add", create 0 as fraction in R, else 0..
*/
intrinsic UnitFraction(Type::MonStgElt, R::RngFracSetDenom) -> FractionElt
	{}
	if Type eq "add" then
		return NumberToFraction( R`BaseRing!0);
	else
		ret := NumberToFraction( R`BaseRing!1);
		ret`InvNumerator := R`BaseRing!1;
		ret`InvPowers := [];
		return ret;
	end if;		
end intrinsic;

/*
I also want to be able to do this with just the base ring.
*/

intrinsic UnitFraction(Type::MonStgElt, R::Rng) -> FractionElt
	{}
	return UnitFraction(Type, RingOfFractionsSetDenom(R));
end intrinsic;

////////////////////////////////////////////////////////////////////
//                                                                //
//                          Powers                                //
//                                                                //
////////////////////////////////////////////////////////////////////

// TODO: if the inverse is stored, make this work for negative integers. Also, this deletes the inverse...
intrinsic '^'(a::FractionElt, n::RngIntElt) -> FractionElt
	{}
	if inverse_stored(a) then
		if n ge 0 then
			return FractionSetDenum(a`Parent, (a`Numerator)^n, a`Denominators, [n*p : p in a`Powers], (a`InvNumerator)^n, [n*p : p in a`InvPowers]);
		else
			return mult_inverse_fraction(a)^(-n);
		end if;
	else
		require n ge 0 : "We need the inverse to take negetive Powers....";
		return FractionSetDenum(a`Parent, (a`Numerator)^n, a`Denominators, [n*p : p in a`Powers]);
	end if;
end intrinsic;


////////////////////////////////////////////////////////////////////
//                                                                //
//                          Expanding and Sorting                 //
//                                                                //
////////////////////////////////////////////////////////////////////

/*
given a fraction a and p >= Maximum(a`Powers), expand a such that a`Powers = [p,...,p]
*/
// I think the right thing to do would be to modify a instead of returning a new element... But I dont really trust that.....
intrinsic ExpandFractionToGivenPower(a::FractionElt, p::RngIntElt) -> FractionElt
	{}
	assert p ge IntMaximum(a`Powers);
	aa := Copy(a);
	for i in [1..#a`Denominators] do
		aa`Numerator := aa`Numerator*aa`Denominators[i]^(p - aa`Powers[i]);
		aa`Powers[i] := p;
	end for;
	assert2 a eq aa;
	return aa;
end intrinsic;

// To the same thing, but only for some denominators...
intrinsic ExpandFractionToGivenPower(a::FractionElt, p::RngIntElt, denoms::SeqEnum) -> FractionElt
	{}
	assert p ge IntMaximum(SelectByMembership(a`Denominators, denoms, a`Powers));
	aa := Copy(a);
	for i in [1..#a`Denominators] do
		if a`Denominators[i] in denoms then
			aa`Numerator := aa`Numerator*aa`Denominators[i]^(p - aa`Powers[i]);
			aa`Powers[i] := p;
		end if;
	end for;
	assert2 a eq aa;
	return aa;
end intrinsic;

intrinsic ExpandFractionToGivenPowerByIndex(a::FractionElt, p::RngIntElt, indexset::SeqEnum) -> FractionElt
	{}
	assert p ge IntMaximum([a`Powers[i] : i in indexset]);
	aa := Copy(a);
	for i in indexset do
		aa`Numerator := aa`Numerator*aa`Denominators[i]^(p - aa`Powers[i]);
		aa`Powers[i] := p;
	end for;
	assert2 a eq aa;
	return aa;
end intrinsic;

intrinsic ExpandFractionToGivenPowerByIndex(a::FractionElt, p::[RngIntElt], indexset::SeqEnum) -> FractionElt
	{}
	assert &and[p[i] ge a`Powers[i] : i in indexset];
	aa := Copy(a);
	for i in indexset do
		aa`Numerator := aa`Numerator*aa`Denominators[i]^(p[i] - aa`Powers[i]);
		aa`Powers[i] := p[i];
	end for;
	assert2 a eq aa;
	return aa;
end intrinsic;


////////////////////////////////////////////////////////////////////
//                                                                //
//                          Checking                              //
//                                                                //
////////////////////////////////////////////////////////////////////

intrinsic HasUniqueDenominators(a::FractionElt) -> BoolElt
	{}
	return #a`Denominators eq #SequenceToSet(a`Denominators);
end intrinsic

// This should have a ~, but changing it would probably break thinks
intrinsic RemoveDoubleDenominatos(a::FractionElt)
	{}
	aold := Copy(a);
	a`Denominators, a`Powers := MergeDuplicate(a`Denominators, a`Powers);
	if InverseStored(a) then
		_, a`InvPowers := MergeDuplicate(aold`Denominators, a`InvPowers);
	end if;

	//TODO: This for the inverse...
	if a`Numerator eq BaseRing(a)!0 then
		for i in [1..#a`Powers] do
			a`Powers[i] := 0;
		end for;
	end if;

	for i in [1..#a`Denominators] do
		if a`Denominators[i] eq BaseRing(a)!1 then
			a`Powers[i] := 0;
		end if;
	end for;
	assert2 a eq aold;
end intrinsic;


////////////////////////////////////////////////////////////////////
//                                                                //
//                          Lifting                               //
//                                                                //
////////////////////////////////////////////////////////////////////

/*
Given a a fraction over R = P / I^i, with I, return the corresponding fraction over S = P / I^{i+1}
Test:
X := CreateEllipticCurveOverP1(Rationals(),1,1);
A<y> := X`A0inf;
kx<x> := BaseRing(A);
c1 := (1+y)/2;
c2 := (1-y)/2;
a := FractionSetDenum(A, -x*(y+1) / 4, [c1,c2],  [1,1], (-(x^2+1)*(y-1)/4), [1,1]);
XX := CreateEllipticCurveOverP1(Rationals(),1,1 : Power := 2);
LiftFraction(a, X`A0inf, XX`A0inf, X`P0inf);
*/
intrinsic LiftFraction(a::FractionElt, S::Rng, P::Rng, n::RngIntElt : denoms := false) -> FractionElt
	{}
	if Type(denoms) eq BoolElt then
		denoms := [S!P!d : d in a`Denominators];
	end if;
	if InverseStored(a) then
		// P! nach vorne???
		// r := P!&*[(a`Denominators[i])^a`Powers[i] : i in [1..#a`Powers]];
		// s := P!&*[(a`Denominators[i])^a`InvPowers[i] : i in [1..#a`Powers]];
		// r := &*[P!(denoms[i])^a`Powers[i] : i in [1..#a`Powers]];
		// s := &*[P!(denoms[i])^a`InvPowers[i] : i in [1..#a`Powers]];

		r := &*[(denoms[i])^a`Powers[i] : i in [1..#a`Powers]];
		s := &*[(denoms[i])^a`InvPowers[i] : i in [1..#a`Powers]];

		u := (S!P!a`Numerator)*(S!P!a`InvNumerator) - r*s;
		uf := FractionSetDenum(S, S!u, [S!P!d : d in denoms], [a`Powers[i] + a`InvPowers[i] : i in [1..#a`Powers]]);
		inv_unlifted := LiftFraction(mult_inverse_fraction_without_inverse(a), S, P, n : denoms := denoms);
		// epsilon := &+[ (-uf)^i : i in [0..n] ]; // = 1/(1+uf), Universe problems..
		epsilon := S!1;
		assert3 (S!u)^(n+1) eq S!0;
		assert3 (uf)^(n+1) eq S!0;
		for i in [1..n] do
			epsilon +:= (-uf)^i;
		end for;
		// inv_lifted := inv_unlifted*(S!1 - uf);
		inv_lifted := inv_unlifted*epsilon;
		ret := FractionSetDenum(S, S!P!a`Numerator, [S!P!d : d in denoms], a`Powers, inv_lifted`Numerator, inv_lifted`Powers);
		return ret;
		// return FractionSetDenum(S, S!P!a`Numerator, [S!P!d : d in denoms], a`Powers, inv_lifted`Numerator, inv_lifted`Powers);
	else
		return FractionSetDenum(S, S!P!a`Numerator, [S!P!d : d in denoms], a`Powers);
	end if;
end intrinsic;

/*
Given a a fraction over S = P / I^{i+1}, return the corresponding fraction over R = P / I^i
*/
intrinsic PushDownFraction(a::FractionElt, R::Rng, P::Rng) -> FractionElt
	{}
	if InverseStored(a) then
		return FractionSetDenum(R, R!P!a`Numerator, [R!P!d : d in a`Denominators], a`Powers, R!P!a`InvNumerator, a`InvPowers);
	else
		return FractionSetDenum(R, R!P!a`Numerator, [R!P!d : d in a`Denominators], a`Powers);
	end if;
end intrinsic;

/*
ideal:
A0inf is stored as k(x)[y] /... which is a field (at least in the reduced case...). Then just divide, and check if the result is a Laurent-Polynomial...
backup-idea: a/s^r = b/s^{r-1} <=> a = b*s <=> a in <s> 
*/
intrinsic ReducePowers(a::FractionElt, key::SeqEnum, X::CurveOverP1)
	{}
	aold := Copy(a);
	for i in [1..#a`Denominators] do
		reduce := a`Powers[i] ge 1;
		while reduce do
			num := a`Numerator / a`Denominators[i];
			if IsPolynomialOverLaurent(num) then
				if (not ((Maximum(key) lt 0) and not PolyInAinf(num, X))) and (not ((Maximum(key) gt 0) and not PolyInA0(num, X))) then
					a`Numerator := num;
					a`Powers[i] -:= 1;
					reduce := a`Powers[i] ge 1;
				else
					reduce := false;
				end if;
			else
				reduce := false;
			end if;
		end while;
	end for;
	if not InverseStored(a) then
		assert2 a eq aold;
		return;
	end if;
	// The inverse
	for i in [1..#a`Denominators] do
		reduce := a`InvPowers[i] ge 1;
		while reduce do
			num := a`InvNumerator / a`Denominators[i];
			if IsPolynomialOverLaurent(num) then
				if (not ((Maximum(key) lt 0) and not PolyInAinf(num, X))) and (not ((Minimum(key) gt 0) and not PolyInA0(num, X))) then
					a`InvNumerator := num;
					a`InvPowers[i] -:= 1;
					reduce := a`InvPowers[i] ge 1;
				else
					reduce := false;
				end if;
			else
				reduce := false;
			end if;
		end while;
	end for;
	assert2 a eq aold;
end intrinsic;

/*
Given a fraction a, check if d is in the divisor list, if no, do nothing,
else remove this divisor
We remove the inverse, if it is stored.
*/
intrinsic RemoveDenominator(a::FractionElt, d::RngElt) -> FractionElt
	{}
	aa := Copy(a);
	aa := a;
	RemoveDoubleDenominatos(aa);

	pos := Position(aa`Denominators, d);
	if pos ne 0 then
		aa`Denominators := RemoveEntry(aa`Denominators, pos);
		aa`Powers := RemoveEntry(aa`Powers, pos);
	end if;
	aa := RemoveAttributeFromObject(aa, "InvPowers");
	aa := RemoveAttributeFromObject(aa, "InvNumerator");

	return aa;
end intrinsic;

intrinsic RemoveSuperfluousDenominators(~a::FractionElt)
	{}
	L := [];
	aa := Copy(a);
	for i in [1..#a`Powers] do
		if a`Powers[i] eq 0 and ( not InverseStored(a) or (a`InvPowers[i] eq 0)) then
			Append(~L, i);
		end if;
	end for;
	for i in Reverse(L) do
		a`Denominators := RemoveEntry(a`Denominators, i);
		a`Powers := RemoveEntry(a`Powers, i);
		if InverseStored(a) then
			a`InvPowers := RemoveEntry(a`InvPowers, i);
		end if;
	end for;
	assert2 a eq aa;
end intrinsic;

intrinsic IsUnit(a::FractionElt, P::RngMPol, I::RngMPol) -> BoolElt
	{}
	// This is not needed anymore...
	d := &*a`Denominators;
	J := ideal< P | P!a`Numerator > + I;
	return P!d in Radical(J);
end intrinsic;

intrinsic CalculateInverse(~a::FractionElt, P::RngMPol, I::RngMPol)
	{}
	// This is not needed anymore
	assert #a`Denominators eq 1; // Not really neccesary, but makes things easier
	// assert IsUnit(a,P,I);

	A := Parent(a`Numerator);
	p := a`Powers[1];
	d := a`Denominators[1];
	n, bs := PowerCoordinatesQuotientRing(A, P, I, [a`Numerator], d);
	// n, bs := PowerCoordinatesQuotientRing(P, I, [P!a`Numerator], P!d);
	b := bs[1];

	if p gt n then
		b *:= d^(p-n);
		n := p;
	end if;
	assert2 d^n eq b*a`Numerator;
	a`InvNumerator := b;
	a`InvPowers := [n - p];
	assert TestInverse(a);
end intrinsic;

intrinsic RemoveInverse(~a::FractionElt)
	{}
	a := RemoveAttributeFromObject(a, "InvNumerator");
	a := RemoveAttributeFromObject(a, "InvPowers");
end intrinsic;

intrinsic RemoveInverse(a::FractionElt) -> FractionElt
	{}
	aa := Copy(a);
	RemoveInverse(~aa);
	return aa;
end intrinsic;

/*
Given:
	- 'a' a fraction with two denominators
	- P, I such that a in given over P / I
	- 'i' 1 or 2
	- 'max_power_tested' a upper limit for testing
return
	- 'b' a fraction such that
		. a = b
		. a does not have the i-th 
*/

StandardMaximalPowerTested := 30;

intrinsic _MakeDenominatorSuperfluous(a::FractionElt, P::RngUPol, I::RngUPol, i::RngIntElt : max_power_tested := StandardMaximalPowerTested) -> FractionElt
	{}
	j := 3 - i; // 2 for i = 1, 1 for i = 2
	ta := Copy(a);
	num := ta`Numerator;
	b := ta`Denominators[j];
	c := ta`Denominators[i];
	m := ta`Powers[i];
	for k in [0..max_power_tested] do
		is_in, tnum := CoordinatesQuotientRing(P,I, P!c^m, P!(num*b^k));
		if is_in then
			aa := FractionSetDenum(ta`Parent`BaseRing, ta`Parent`BaseRing!tnum, [b], [ta`Powers[j] + k]);
			assert2 a eq aa;
			return aa;
		end if;
	end for;
	error "this failed, try a higher maximal power"; 
end intrinsic;

intrinsic _MakeDenominatorSuperfluous(a::FractionElt, P::RngMPol, I::RngMPol, i::RngIntElt, j::RngIntElt : max_power_tested := StandardMaximalPowerTested) -> FractionElt
	{}
	// j := 3 - i; // 2 for i = 1, 1 for i = 2
	ta := Copy(a);
	num := ta`Numerator;
	b := ta`Denominators[j];
	c := ta`Denominators[i];
	m := ta`Powers[i];
	for k in [0..max_power_tested] do
		is_in, tnum := CoordinatesQuotientRing(P,I, P!c^m, P!(num*b^k));
		if is_in then
			// aa := FractionSetDenum(ta`Parent`BaseRing, ta`Parent`BaseRing!tnum, [b], [ta`Powers[j] + k]);
			ta`Numerator := ta`Parent`BaseRing!tnum;
			ta`Powers[j] +:= k;
			ta`Denominators := RemoveEntry(ta`Denominators, i);
			ta`Powers := RemoveEntry(ta`Powers, i);
			assert2 a eq ta;
			return ta;
		end if;
	end for;
	max_power_tested;
	error "this failed, try a higher maximal power";
end intrinsic;

intrinsic MakeDenominatorSuperfluous(a::FractionElt, P::RngUPol, I::RngUPol, i::RngIntElt : max_power_tested := StandardMaximalPowerTested) -> FractionElt
	{}
	aa := _MakeDenominatorSuperfluous(a, P, I, i : max_power_tested := max_power_tested);
	if InverseStored(a) then
		aainv := _MakeDenominatorSuperfluous(a^-1, P, I, i : max_power_tested := max_power_tested);
		aa`InvNumerator := aainv`Numerator;
		aa`InvPowers := aainv`Powers;
		assert TestInverse(aa);
	end if;
	assert2 a eq aa;
	return aa;
end intrinsic;

intrinsic MakeDenominatorSuperfluous(a::FractionElt, P::RngMPol, I::RngMPol, i::RngIntElt, j::RngIntElt : max_power_tested := StandardMaximalPowerTested) -> FractionElt
	{}
	aa := _MakeDenominatorSuperfluous(a, P, I, i, j : max_power_tested := max_power_tested);
	if InverseStored(a) then
		aainv := _MakeDenominatorSuperfluous(a^-1, P, I, i, j : max_power_tested := max_power_tested);
		aa`InvNumerator := aainv`Numerator;
		aa`InvPowers := aainv`Powers;
		assert TestInverse(aa);
	end if;
	assert2 a eq aa;
	return aa;
end intrinsic;

intrinsic MakeDenominatorSuperfluous(~a::FractionElt, P::RngMPol, I::RngMPol, i::RngIntElt, j::RngIntElt : max_power_tested := StandardMaximalPowerTested)
	{}
	a := MakeDenominatorSuperfluous(a, P, I, i, j : max_power_tested := max_power_tested);
end intrinsic;

intrinsic MakeDenominatorSuperfluous(~a::FractionElt, P::RngMPol, I::RngMPol, keep::RngIntElt : max_power_tested := StandardMaximalPowerTested)
	{}
	j := keep;
	n := #a`Denominators;
	for _ in [1..n-1] do
		i := j eq 1 select 2 else 1;
		MakeDenominatorSuperfluous(~a, P, I, i, j : max_power_tested := max_power_tested);
		if i eq 1 then
			j -:= 1;
		end if;
	end for;
end intrinsic;

intrinsic MakeDenominatorSuperfluous(~a::FractionElt, P::RngUPol, I::RngUPol, i::RngIntElt : max_power_tested := StandardMaximalPowerTested)
	{}
	a := MakeDenominatorSuperfluous(a, P, I, i : max_power_tested := max_power_tested);
end intrinsic;

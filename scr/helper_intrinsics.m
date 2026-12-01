intrinsic seq_to_elt( B::., v::. ) -> .
	{}
	assert #B eq #v;
	if #B eq 0 then
		return 0;
	end if;
	return &+ [ v[i] * B[i] : i in [1..#B] ];
end intrinsic;

// ChatGPT
// Maybe HasAttribute is better / faster
intrinsic IsAssigned(rec::., name::.) -> BoolElt
	{}
	tb := GetTraceback();
	SetTraceback(false);
    try
        _ := rec``name; // double-backticks forces field evaluation
		SetTraceback(tb);
        return true;
    catch e
		SetTraceback(tb);
        return false;
    end try;
end intrinsic;

// ChatGPT
// A[P[i]] eq S[i];
intrinsic SortSignum(A::SeqEnum) -> SeqEnum, RngIntElt
	{}
    // A: list of unique integers
    S := Sort(A);
    n := #A;
    perm := [];
    for x in S do
        Append(~perm, Index(A, x));
    end for;
    P := Sym(n) ! perm;
    return S, Sign(P);
end intrinsic;

/*
removes the idx-entry from the SeqEnum Seq
ChatGPT
*/
intrinsic RemoveEntry(Seq::SeqEnum, idx::RngIntElt) -> SeqEnum
	{}
    return [ Seq[i] : i in [1..#Seq] | i ne idx ];
end intrinsic;
intrinsic RemoveEntry(Seq::List, idx::RngIntElt) -> SeqEnum
	{}
    return [* Seq[i] : i in [1..#Seq] | i ne idx *];
end intrinsic;

intrinsic RemoveLast(Seq::SeqEnum) -> SeqEnum
	{}
	return [Seq[i] : i in [1..#Seq - 1]];
end intrinsic;

// ChatGPT
intrinsic RemovePositions(L::SeqEnum, pos::SeqEnum) -> SeqEnum
	{}
    result := [];
    for i in [1..#L] do
        if not i in pos then
            Append(~result, L[i]);
        end if;
    end for;
    return result;
end intrinsic;

// ChatGPT
intrinsic ReplaceChar(s::MonStgElt, old::MonStgElt, new::MonStgElt) -> MonStgElt
	{}
    t := "";
    for i in [1..#s] do
        if s[i] eq old then
            t cat:= new;
        else
            t cat:= s[i];
        end if;
    end for;
    return t;
end intrinsic;

intrinsic ReplaceBlock(s::MonStgElt, old::MonStgElt, new::MonStgElt) -> MonStgElt
	{}
    t := "";
	i := 1;
    while i in [1..#s] do
        if &*[s[j] : j in [i..Minimum(#s,i+#old-1)]] eq old then
            t cat:= new;
			i +:= #old;
        else
            t cat:= s[i];
			i +:= 1;
        end if;
    end while;
    return t;
end intrinsic;


intrinsic LatexNumberList(L::.) -> MonStgElt
	{}
	return "("*Join([Sprint(ell) : ell in L], ", ")*")";
end intrinsic;

// ChatGPT
intrinsic FixLatexExponents(s::MonStgElt) -> MonStgElt
{}
    t := "";
    i := 1;
    while i le #s do
        if s[i] eq "^" then
            t cat:= "^";
            i +:= 1;

            if i le #s and s[i] eq "{" then
                t cat:= "{";
            else
                t cat:= "{";
                while i le #s and
                      ((s[i] ge "0" and s[i] le "9") or
                       (s[i] ge "a" and s[i] le "z") or
                       (s[i] ge "A" and s[i] le "Z")) do
                    t cat:= s[i];
                    i +:= 1;
                end while;
                t cat:= "}";
                continue;
            end if;
        else
			if s[i] ne "*" then
	            t cat:= s[i];
			end if;
        end if;

        i +:= 1;
    end while;

    return t;
end intrinsic;

intrinsic InsertCdotAfterLaurentDivision(str::MonStgElt) -> MonStgElt
{}
    i := 1;
    out := "";

    while i le #str do
        // Look for "/s"
        if i lt #str and str[i] eq "/" and str[i+1] eq "s" then
            start := i;

            // Copy "/s"
            out cat:= "/s";
            i +:= 2;

            // Optional exponent
            if i le #str and str[i] eq "^" then
                out cat:= "^";
                i +:= 1;

                // Case: s^{...}
                if i le #str and str[i] eq "{" then
                    braceLevel := 1;
                    out cat:= "{";
                    i +:= 1;

                    while i le #str and braceLevel gt 0 do
                        out cat:= str[i];

                        if str[i] eq "{" then
                            braceLevel +:= 1;
                        elif str[i] eq "}" then
                            braceLevel -:= 1;
                        end if;

                        i +:= 1;
                    end while;

                // Case: s^12 or s^-3
                else
                    while i le #str and
                          (str[i] in "0123456789-" ) do
                        out cat:= str[i];
                        i +:= 1;
                    end while;
                end if;
            end if;

            // Preserve spaces
            j := i;
            while j le #str and str[j] eq " " do
                out cat:= " ";
                j +:= 1;
            end while;

            // Insert \cdot if next non-space char is a letter
            if j le #str and str[j] ne "+" then
                out cat:= "\\cdot ";
            end if;

            i := j;

        else
            out cat:= str[i];
            i +:= 1;
        end if;
    end while;

    return out;
end intrinsic;

intrinsic PolyToLatex(p::.) -> MonStgElt
	{}
	r := Sprint(p);
	r := FixLatexExponents(r);
	r := ReplaceChar(r, "x", "s");
	r := InsertCdotAfterLaurentDivision(r);
	return r;
end intrinsic;

intrinsic IntMaximum(L::SeqEnum) -> RngIntElt
	{}
	if L eq [] then
		return 0;
	else
		return Maximum(L);
	end if;
end intrinsic;

// ChatGPT
function _ListToSting(U, short)
    s := "[";
	comma := ",";
	remove := 1;
	if not short then
		comma cat:= " ";
		remove := 2;
	end if;
    for u in U do
        s cat:= Sprint(u) cat comma;
    end for;
    // Remove the trailing comma+space if there were elements
    if #U gt 0 then
        s := s[1..#s-remove];
    end if;
    s cat:= "]";
    return s;
end function;

intrinsic ListToSting(U::SeqEnum : short := false) -> MonStgElt
	{}
    return _ListToSting(U, short);
end intrinsic;

intrinsic ListToSting(U::List : short := false) -> MonStgElt
	{}
    return _ListToSting(U, short);
end intrinsic;


intrinsic ListToSting(a::RngElt : short := true) -> MonStgElt
	{}
	return Sprint(a);
end intrinsic;

intrinsic CountNegatives(L::SeqEnum) -> RngIntElt
	{}
	return &+[ x lt 0 select 1 else 0 : x in L ];
end intrinsic;

intrinsic CountPositives(L::SeqEnum) -> RngIntElt
	{}
	return &+[ x gt 0 select 1 else 0 : x in L ];
end intrinsic;

/*
Given two lists a,b, test if a is a subset of b
ChatCPT
*/
intrinsic IsSubsetSet(a::SeqEnum, b::SeqEnum) -> BoolElt
	{Tests if a is a subset of b}
    return SequenceToSet(a) subset SequenceToSet(b);
end intrinsic;

// ChatGPT
intrinsic CountSpecial(L::[RngIntElt], B::[BoolElt], A0::BoolElt) -> RngIntElt
{Given a list L of integers, a list B of bools, and a boolean A0:
 - if A0 is true, count all negative n in L such that B[-n] is true;
 - if A0 is false, count all positive n in L such that B[n] is true.}
    count := 0;
    for n in L do
        if A0 then
            if n lt 0 and -n le #B and B[-n] then
                count +:= 1;
            end if;
        else
            if n gt 0 and n le #B and B[n] then
                count +:= 1;
            end if;
        end if;
    end for;
    return count;
end intrinsic;

intrinsic CompareRings(R1::Rng, R2::Rng) -> BoolElt
	{}
	tb := GetTraceback();
	SetTraceback(false);
	try
		ret := R1 eq R2;
		SetTraceback(tb);
		return ret;
	catch e
		SetTraceback(tb);
		return false;
	end try;
end intrinsic;

intrinsic CoerseList(A::., L::SeqEnum) -> SeqEnum
	{}
	return [A!l : l in L];
end intrinsic;

// ChatGPT?
intrinsic MergeDuplicate(L1::SeqEnum, L2::SeqEnum) -> SeqEnum, SeqEnum
	{}
    assert #L1 eq #L2;
    R1 := [];
    R2 := [];
    for i in [1..#L1] do
        ind := Index(R1, L1[i]);
        if ind eq 0 then
            // Not found, so append to result lists
            Append(~R1, L1[i]);
            Append(~R2, L2[i]);
        else
            // Found, so sum the corresponding R2 entry
            R2[ind] +:= L2[i];
        end if;
    end for;
    return R1, R2;
end intrinsic;

// ChatGPT
intrinsic SelectByMembership(L1::SeqEnum, L2::SeqEnum, Pow::SeqEnum) -> SeqEnum
{Given three lists L1, L2, Pow, returns the subsequence of Pow corresponding to those i with L1[i] in L2.}
    require #L1 eq #Pow: "L1 and Pow must have the same length";
    R := [];
    for i in [1..#L1] do
        if L1[i] in L2 then
            Append(~R, Pow[i]);
        end if;
    end for;
    return R;
end intrinsic;

// ChatGPT
intrinsic SelectNonMembership(L1::SeqEnum, L2::SeqEnum, Pow::SeqEnum) -> SeqEnum, SeqEnum
{Given lists L1, L2, Pow, returns two lists: L = elements of L1 not in L2, R = corresponding elements of Pow.}
    require #L1 eq #Pow: "L1 and Pow must have the same length";
    L := [];
    R := [];
    for i in [1..#L1] do
        if not L1[i] in L2 then
            Append(~L, L1[i]);
            Append(~R, Pow[i]);
        end if;
    end for;
    return L, R;
end intrinsic;

// It is so stupid that this does not aready work...
// intrinsic '^' (I::RngUPol, n::RngIntElt) -> RngUPol
// 	{}
// 	assert #Generators(I) eq 1;
// 	assert IsField(BaseRing(I));
// 	return ideal< PolynomialRing(BaseRing(I)) | Generator(I)^n >;
// end intrinsic;

// ChatGPT
intrinsic PadToLength(str::MonStgElt, n::RngIntElt) -> MonStgElt
{Appends spaces to the string str so that it has length n. Does nothing if #str >= n.}
	return #str ge n select str else str cat " "^(n-#str);
    // len := #str;
    // if len ge n then
    //     return str;
    // else
    //     return str cat Join([ " " : i in [1..n-len] ], "");
    // end if;
end intrinsic;

intrinsic '+' (L1::[RngMPolResElt], L2::[RngMPolResElt]) -> SeqEnum[RngMPolResElt]
	{}
	assert #L1 eq #L2;
	return [ L1[i] + L2[i] : i in [1..#L2]];
end intrinsic;

intrinsic '-' (L1::[RngMPolResElt], L2::[RngMPolResElt]) -> SeqEnum[RngMPolResElt]
	{}
	assert #L1 eq #L2;
	return [ L1[i] - L2[i] : i in [1..#L2]];
end intrinsic;

intrinsic '+' (L1::[FldElt], L2::[FldElt]) -> SeqEnum[FldElt]
	{}
	assert #L1 eq #L2;
	return [ L1[i] + L2[i] : i in [1..#L2]];
end intrinsic;

intrinsic BoolToInt(b::BoolElt) -> RngIntElt
	{Converts a boolean `b` to 1 if true, 0 if false.}
    return b select 1 else 0;
end intrinsic;


// ChatGPT, my improvements, it was broken and bad before...
intrinsic RemoveAttributeFromObject(obj::., attr::MonStgElt) -> .
{Return a copy of 'obj' with the given attribute unset, by rebuilding a new
 object of the same type and copying all other attributes that are currently set.}

    // Get list of attributes declared for this type
    attrs := GetAttributes(Type(obj));

    require attr in attrs : "Attribute " * attr * " is not declared for this type.";

	newobj := New(Type(obj));

    // Loop and copy all attributes except the one to remove
    for a in attrs do
        if a eq attr then
            continue;
        end if;
        if HasAttribute(obj, a) then
			newobj``a := obj``a;
        end if;
    end for;

    return newobj;
end intrinsic;

intrinsic SelectByKey(P::[RngIntElt], Key::[RngIntElt], pos::BoolElt) -> SeqEnum[RngIntElt]
	{}
	return [ P[i] : i in [1..#Key] | (Key[i] gt 0) eq pos ];
end intrinsic;


////////////////////////////////////////////////////////////////////////////////////////////////
////////////////////////////////////////////////////////////////////////////////////////////////
////////////////////////////////////////////////////////////////////////////////////////////////
////////////////////////////////////////////////////////////////////////////////////////////////
////////////////////////////////////////////////////////////////////////////////////////////////
////////////////////////////////////////////////////////////////////////////////////////////////
////////////////////////////////////////////////////////////////////////////////////////////////
////////////////////////////////////////////////////////////////////////////////////////////////
////////////////////////////////////////////////////////////////////////////////////////////////

// ChatGPT
intrinsic PolyToPolyRing(f::RngUPolElt, P::RngMPol) -> RngMPolElt
{Given a univariate polynomial f and a multivariate polynomial ring P in one variable,
returns the corresponding polynomial in P.}
	return Evaluate(f, P.1);
	// assert2 Rank(P) eq 1;
	// assert2 BaseRing(Parent(f)) eq BaseRing(P);
    // // require Rank(P) eq 1 : "P must have one variable";
    // // R := BaseRing(P);

    // // // Optionally, check that f is over the same (or coercible) base ring as P
    // // require BaseRing(Parent(f)) eq R : "Base rings of f and P must match";

    // // coeffs := [ Monomial(P, [i]) * Coefficient(f, i) : i in [0..Degree(f)] ];
	// if f eq 0 then
	// 	return P!0;
	// end if;
	// return &+[ P.1^i * Coefficient(f,i) : i in [0..Degree(f)] ];
    // // return &+coeffs;
end intrinsic;

intrinsic ToUnivariate(f::RngMPolElt) -> RngUPolElt
	{}
    S := PolynomialRing(BaseRing(Parent(f)));

	if f eq 0 then
		return S!0;
	end if;

	coeffs := Coefficients(f);
	mon_degs := [ Degree(m) : m in Monomials(f) ];

    return &+[coeffs[i]*S.1^mon_degs[i] : i in [1..#coeffs]];
end intrinsic;

// ChatGPT, I fixed it
intrinsic PolynomialRepresentative(u::FldFunElt, P::RngMPol) -> RngMPolElt
{Given a function field element u (in a field F = k(x)[y]/(relation)),
 returns the polynomial in k[x,y] corresponding to u, if possible}

    coeffs := Eltseq(u);

    // Build the corresponding polynomial
    pol := P!0;
    for i in [1..#coeffs] do
        ci := coeffs[i];
        c_poly := P!Evaluate(ci, P.2);
        pol +:= c_poly * P.1^(i-1);
    end for;

    return pol;
end intrinsic;

intrinsic PolynomialRepresentative(u::FldFunElt) -> RngMPolElt
{Given a function field element u (in a field F = k(x)[y]/(relation)),
 returns the polynomial in k(x)[y] corresponding to u, if possible}

    coeffs := Eltseq(u);
	kx := BaseField(Parent(u));
	P := PolynomialRing(kx);

    // Build the corresponding polynomial
    pol := P!0;
    for i in [1..#coeffs] do
        pol +:= coeffs[i] * P.1^(i-1);
    end for;

    return pol;
end intrinsic;

intrinsic PolynomialRepresentative(Seq::SeqEnum) -> SeqEnum
	{}
	return [PolynomialRepresentative(s) : s in Seq];
end intrinsic;


/*
Given an f in k(x), check if f in k[x,x^-1]
*/
intrinsic IsLaurent(f::FldFunRatUElt) -> BoolElt
	{}
	return Denominator(f) eq Parent(f).1^Degree(Denominator(f));
end intrinsic;

intrinsic IsPolynomialOverLaurent(f::RngUPolResElt) -> BoolElt
	{}
	return &and [ IsLaurent(c) : c in Coefficients(f) ];
end intrinsic;

// given an element a in k[t,t^-1] k(t), return true if a in k[t^-1], and false otherwise
intrinsic NegativeLaurent(a::FldFunRatUElt) -> BoolElt
	{}
	k := BaseRing(Parent(a));
	kt := PolynomialRing(k);
	D := Denominator(a);
	ret := (D eq kt.1^Degree(D)) and (Degree(kt!(a*D)) le Degree(D));
	return ret;
end intrinsic;

// given f = c*s^n (with n positive or negative), return c;
intrinsic LaurentLeadingCoefficient(f::FldFunRatUElt) -> FldElt
	{}
	k := BaseRing(Parent(f));
	kt := PolynomialRing(k);
	if (f in kt) then
		return LeadingCoefficient(kt!f);
	else
		return k!(f*Denominator(f));
	end if;
end intrinsic;

// interprets B as row vector and return B*M;
intrinsic FamilyMultiplication(B::SeqEnum,M::AlgMatElt) -> SeqEnum
	{}
	return [seq_to_elt(B,[M[i,j] : i in [1..NumberOfRows(M)]]) : j in [1..NumberOfColumns(M)]];
end intrinsic;

function seq_to_elt_no_list(B,v)
	assert #B eq #v;
	ret := v[1] * B[1];
	for i in [2..#B] do
		ret := ret + v[i] * B[i];
	end for;
	return ret;
end function;

intrinsic FamilyMultiplicationNoList(B::SeqEnum,M::AlgMatElt) -> SeqEnum
	{}
	return [seq_to_elt_no_list(B,[M[i,j] : i in [1..NumberOfRows(M)]]) : j in [1..NumberOfColumns(M)]];
end intrinsic;

intrinsic FamilyMultiplication(B::SeqEnum,M::ModMatFldElt) -> SeqEnum
	{}
	return [seq_to_elt(B,[M[i,j] : i in [1..NumberOfRows(M)]]) : j in [1..NumberOfColumns(M)]];
end intrinsic;

intrinsic FamilyMultiplication(B::List,M::AlgMatElt) -> List
	{}
	return [* seq_to_elt(B,[M[i,j] : i in [1..NumberOfRows(M)]]) : j in [1..NumberOfColumns(M)]*];
end intrinsic;


// takes in an f \in k[s,s^-1] \subset k(s), and returns f(s^-1)
intrinsic InvertLaurentPolynomial(f::FldFunRatUElt) -> FldFunRatUElt
	{}
	assert2 IsLaurent(f);
	return Evaluate(f, Parent(f).1^-1);

	// if f eq 0 then
	// 	return 0;
	// else
	// 	assert2 IsLaurent(f);
		
	// 	k := BaseRing(Parent(f));
	// 	kss := RationalFunctionField(k);
	// 	n := Numerator(f);
	// 	d := Denominator(f);
	// 	// f = n/d
	// 	assert3 d eq kss.1^Degree(d);
	// 	// ensures f \in k[s,s^-1]
	// 	C := Coefficients(n);
	// 	// n = c_0 s^0 + ... + c_r s^r
	// 	nsi := seq_to_elt([kss.1^(-i+1) : i in [1..#C]],C);
	// 	// n(s^-1) = c_0 s^0 + ... c_r s^-r
	// 	fsi := d * nsi;
	// 	// f(s^-1) = n(s^-1) * a^-1*s^D

	// 	// assert fsi eq Evaluate(f, Parent(f).1^-1);
		
	// 	return fsi;
	// end if;
end intrinsic;

// does the same thing as inverse_s_in_Laurent_Polynomial, but for a sequence
intrinsic InvertLaurentPolynomial(v::SeqEnum) -> SeqEnum
	{}
	return [ InvertLaurentPolynomial(f) : f in v];
end intrinsic;

intrinsic InvertLaurentPolynomial(M::AlgMatElt) -> AlgMatElt
	{}
	return Parent(M)!InvertLaurentPolynomial(Eltseq(M));
end intrinsic;

intrinsic InvertLaurentPolynomialSequence(v::SeqEnum) -> SeqEnum
	{}
	return [ InvertLaurentPolynomial(f) : f in v];
end intrinsic;

// takes f \in k[s,s^-1][x1,...,xn] (given over k(s)), and returns f(s^-1,x1,....,xn)
// Types: Because I want to allow uni- and multi- polynomial rings, I use Rng
// it there a Iype that allows both?
intrinsic InvertPolynomialOverLaurent(f::RngElt) -> RngElt
	{}
	if f eq 0 then
		return 0;
	end if;
	return seq_to_elt(Monomials(f),InvertLaurentPolynomialSequence(Coefficients(f)));
end intrinsic;

// does the same thing as invert_s_in_Polynomial_over_Laurent, but for a sequence
intrinsic InvertPolynomialOverLaurentSequence(v::SeqEnum) -> SeqEnum
	{}
	return [ InvertPolynomialOverLaurent(f) : f in v];
end intrinsic;

/*
Given a polynomial f = t^n*g, where t does not divide g, return g
Does not work for f = 0
(note: I have (mostly for fun) asked ChatGPT how to write this intrinsic, but I knew before how to do this (it is really not hard), but I did use one line of code from there, because it was slightly shorter...)
*/
intrinsic FactorPolynomialVariable(f :: RngUPolElt) -> RngUPolElt
	{}
	assert f ne 0;
	n := Minimum([i : i in [0..Degree(f)] | Coefficient(f,i) ne 0]);
	return f div (Parent(f).1)^n;
end intrinsic;

intrinsic FactorPolynomialVariablePower(f :: RngUPolElt) -> RngUPolElt
	{}
	assert f ne 0;
	n := Minimum([i : i in [0..Degree(f)] | Coefficient(f,i) ne 0]);
	return n;
end intrinsic;

/*
Given
	- f = \sum_j a_j s^j in k[s,s^-1] \subset k(s)
	- i \in Z
Return
	- a_i
*/
intrinsic LaurentCoefficient(f::FldFunRatUElt, i::RngIntElt) -> RngElt
	{}
	if f eq 0 then
		return 0;
	end if;
	P := PolynomialRing(BaseRing(Parent(f)));
	d := Denominator(f);
	assert d eq P.1^Degree(d);
	// test if f is really a Laurent Polynomial
	g := P!(d*f);
	if i ge -Degree(d) then
		return Coefficient(g,i + Degree(d));
	else
		return 0;
	end if;
end intrinsic;

/*
Given f = sum_{j = n}^m a_j a^j, with an != 0, am != 0, return m, n.
If f = 0, return 0,0
*/
intrinsic LaurentDegree(f::FldFunRatUElt) -> RngIntElt, RngIntElt
	{}
	if f eq 0 then
		return 0,0;
	else
		d := Denominator(f);
		n := Numerator(f);
		ns := FactorPolynomialVariable(n);
		return Degree(n) - Degree(d), -Degree(d) + Degree(n) - Degree(ns);
	end if;
end intrinsic;


/*
given
    - a polynomial p in k[x,x^-1][y] (given in k(x)[y])
return
	- q in k[y,x], n in N such that p = q / x^n
		. Note that y is in the front....!!!!!!
*/
/*
Test:
k := Rationals();
kx<x> := RationalFunctionField(k);
kxy<y> := PolynomialRing(kx);
p := y/x^3 + x^2 + 2*y^2/x;
PolynomialOverLaurentIntoFraction(p);
*/
intrinsic PolynomialOverLaurentIntoFraction(p::RngUPolElt : kyx := false) -> RngMPolElt, RngIntElt
	{}
	kx<x> := BaseRing(Parent(p)); // k(x);
	k := BaseRing(kx); // k
	kt<t> := PolynomialRing(k);
	
	if Type(kyx) eq BoolElt then
		kyx := PolynomialRing(k,2);
	end if;

	coeffs := Coefficients(p);
	// find the maximal power in the denominator...
	// den_degs := [ Degree(Denominator(c)) : c in coeffs ];
	// den_degs := [];
	// for c in coeffs do
	//	Append(~den_degs, LaurentDegree(c));
	///end for;
	// n := Maximum(Maximum(den_degs),0);
	n := IntMaximum([ Degree(Denominator(c)) : c in coeffs ]);

	coeffs_new := [ kt!(x^n*c) : c in coeffs ];
	phi := hom< kt -> kyx | kyx.2 >;

	q := seq_to_elt( [ phi(c) : c in coeffs_new ], [ kyx.1^i : i in [0..#coeffs - 1] ]);

	return q, n;
end intrinsic;


/*
Given a polynomial f = t^n*g, where t does not divide g, return g
Does not work for f = 0

(note: I have (mostly for fun) asked ChatGPT how to write this function, but I knew before how to do this (it is really not hard), but I did use one line of code from there, because it was slightly shorter...)
*/
function factor_t_out(f)
	assert f ne 0;
	n := Minimum([i : i in [0..Degree(f)] | Coefficient(f,i) ne 0]);
	return f div (Parent(f).1)^n;
end function;


/*
Given
	- M \in k[s,s^-1]^(n*m) (given over k(s))
return
	- U \in k[s,s^-1]^(r*m)
such that
	- the rows of U are a k[s]-basis of RowSpace(M) \cap k[s]^(1*m)

If inv = true, we calculate the intersection with k[s^-1]^(1*m)

Theoretical Background: Diss, at the moment 'algebra_lemmata', maybe I will move it to 'H1_of_curves_over_P1'
There I work with columns, here with rows
*/
intrinsic IntersectionLaurentModulePolynomialRing(M::AlgMatElt : inv := false) -> AlgMatElt
	{}
	ks := Parent(M[1,1]); // k(s)

	if inv then
		return InvertLaurentPolynomial(Matrix(ks, IntersectionLaurentModulePolynomialRing(InvertLaurentPolynomial(M))));
	end if;

	k := BaseRing(ks);
	kt := PolynomialRing(k);
	
	d := Denominator(M);
	assert d eq kt.1^Degree(d);
	// ensures M \in k[s,s^-1]^(n*m)
	
	Mt := RMatrixSpace(kt,NumberOfRows(M),NumberOfColumns(M))!(d*M);
	// d*M as matrix over the Polynomial Ring, note that M and Mt have the same row space (over k[s,s^-1])
	S,_,Q := SmithForm(Mt);
	// S = P*Mt*Q (P is not nedded)
	// note that P*Mt has the same row space as Mt
	
	for i in [1..Rank(S)] do
		S[i,i] := factor_t_out(S[i,i]);
	end for;
	// this does not change the k[s,s^1]-row space of S, since s^i is a unit
	S := RemoveZeroRows(S);
	// also does not change the row space
	// Now: The rows of the new S are clearly a k[s]-basis of RowSpace(S) \cap k[s]^(1*r). Since Q is invertible, we can directly translate this back...
	U := S*Q^(-1);
	return U;
end intrinsic;

























// Given f and g in k(x)[y], decides if f*x^i = g for some integer i.
// Returns true, i if so, else false, 0.
// Almost completly written by me, a tiny ChatGPT
intrinsic MulPowerMatch(f::RngUPolElt, g::RngUPolElt) -> BoolElt, RngIntElt
	{}
    S := Parent(f);
    R := BaseRing(S);
    if f eq 0 then
        return g eq 0, 0;
    end if;
    quot := LeadingCoefficient(g) / LeadingCoefficient(f);
    i := LaurentDegree(quot);
    if (quot eq R.1^i) and (f*R.1^i eq g ) then
            return true, i;
    end if;
    return false, 0;
end intrinsic;

// ChatGPT
intrinsic FindMulPowerInList(p::RngUPolElt, L::[RngUPolElt]) -> RngIntElt, RngIntElt
	{}
    for idx in [1..#L] do
        bln, i := MulPowerMatch(p, L[idx]);
        if bln then
            return idx, i;
        end if;
    end for;
    return 0, 0;
end intrinsic;


/*
For lambda in a Q-algebra, and n a non-negative integer, return lambda*(lambda-1)*...*(lambda-n+1)/n!, and 1 for n = 0
*/
intrinsic ExtendedBinomial(lambda::FldElt, n::RngIntElt) -> FldElt
	{}
	if n eq 0 then
		return Parent(lambda)!1;
	else
		return lambda/n*ExtendedBinomial(lambda-1,n-1);
	end if;
end intrinsic;

/*
given
    - a ring R = P / I, where P is a polynomial ring
    - gens = [g1,...,gn] in R
    - a in R (given in P)
do
    - check if a in < gens >
    - if yes, return lambda, such that 1 = sum lambda_i*gi;

// Maybe change the Monomial order glex???
*/
intrinsic CoordinatesQuotientRing(P::RngMPol, I::RngMPol, gens::[RngMPolElt], a::RngMPolElt) -> BoolElt, SeqEnum
	{}
    gens_combined := gens cat Generators(I);
    // GB := GroebnerBasis(I);
    // gens_combined := GB cat gens;
    J := IdealWithFixedBasis(gens_combined);
    if a in J then
        coord := Coordinates(J,P!a);
        ret := coord[1..#gens];
        // ret := coord[1+#GB..#coord];
        return true, ret;
    else
        return false, [];
    end if;
end intrinsic;

intrinsic CoordinatesQuotientRing(P::RngMPol, I::RngMPol, gen::RngMPolElt, a::RngMPolElt) -> BoolElt, RngMPolElt
	{}
	ret1, ret2 := CoordinatesQuotientRing(P, I, [gen], a);
	if ret1 then
		return ret1, ret2[1];
	else
		return ret1, 0;
	end if;
end intrinsic;

intrinsic CoordinatesQuotientRing(P::RngUPol, I::RngUPol, gen::RngUPolElt, a::RngUPolElt) -> BoolElt, RngUPolElt
	{}
	assert IsPrincipal(I);
	assert #Generators(I) eq 1;
	genI := Representative(Generators(I));

	genJ, u, v := XGCD(genI, gen);
	if a mod genJ eq 0 then
		lambda := a div genJ;
		lambda *:= v;
		return true, lambda;
	else
		return false, 0;
	end if;
end intrinsic;

intrinsic Eltseq(t::Tup) -> SeqEnum
	{}
	return [ t[i] : i in [1..#t] ];
end intrinsic;

// ChatGPT
function CompositionsNonNeg(n, m)
    if m eq 1 then
        return [[n]];
    end if;
    result := [];
    for a in [0..n] do
        for tail in CompositionsNonNeg(n-a, m-1) do
            Append(~result, [a] cat tail);
        end for;
    end for;
    return result;
end function;

/*
Given:
	- lambda, L sequences of the same length of elements of a ring A
	- r a natural number
Return:
	- k a natural number
	- mu a sequence with #mu = #L
Such that
	- (sum lambda[i]*L[i])^k = sum mu[i]*L[i]^r
ChatGPT, based on my ideas, and with a bunch of my inprovements
Also, required fixing by me

Test:
A<x,y> := PolynomialRing(Rationals(), 2);
lambda := [2,3];
L := [x,y];
r := 2;

k, mu := PowerDecomposition(lambda, L, r);

k;   // 3
mu;  // Gives coefficients in A

&+[mu[i]*L[i]^r : i in [1..#L]] eq (&+[lambda[i]*L[i] : i in [1..#L]])^k;
*/
intrinsic PowerDecomposition(lambda::SeqEnum, L::SeqEnum, r::RngIntElt)
    -> RngIntElt, SeqEnum
{Given sequences lambda,L over a ring A of length m and integer r >= 1,
 returns k = m*(r-1)+1 and sequence mu such that
 (sum lambda[i]*L[i])^k = sum mu[i]*L[i]^r.}

    m := #lambda;
    require m eq #L: "lambda and L must have the same length";
    require r ge 1: "r must be positive";

    A := Universe(L);
    k := m*(r-1) + 1;

    mu := [ A!0 : i in [1..m] ];

    for exps in CompositionsNonNeg(k, m) do
        // multinomial coefficient
        coeff := A!Multinomial(k, exps);

        // find index j with exponent >= r
        for j in [1..m] do
            if exps[j] ge r then
                newExps := exps;
                newExps[j] -:= r;
                remTerm := &*[ (lambda[i]*L[i])^newExps[i] : i in [1..m] ];
				remTerm *:= lambda[j]^r;
                mu[j] +:= coeff * remTerm;
                break j;
            end if;
        end for;
    end for;

	assert3 &+[mu[i]*L[i]^r : i in [1..#L]] eq (&+[lambda[i]*L[i] : i in [1..#L]])^k;
    return k, mu;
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
intrinsic PowerCoordinatesQuotientRing(A::RngMPolRes, P::RngMPol, I::RngMPol, gens::[RngMPolResElt], c::RngMPolResElt )  -> RngIntElt, SeqEnum[RngMPolResElt]
	{}
    gens_combined := [P!g : g in gens] cat GroebnerBasis(I);
	cc := P!c;
    PP := P;
    P := PolynomialRing(BaseRing(P), Rank(P), "grevlex");
    // I think this makes the coordinates function run much faster
    J := IdealWithFixedBasis([P!g : g in gens_combined]);
    assert3 P!cc in Radical(J); // this cost a lot of time!
    m := 0;
    // A := PP / I;
    while true do // this looks scary...
        //cm := P!PP!A!(c^m);
        cm := P!cc^m; // for some reason, this is faster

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
            return m, [A!PP!r : r in ret];
        end if;
        m := m + 1;
    end while;
end intrinsic;

/*
given
    - a ring A = P / I, where P is a polynomial ring
    - gens = [g1,...,gn] in R
    - c in R (given in P)
	- r a natural number
such that
    - c^mm in < gens >_R for some mm
do
    - return m and lambda, such that c^m = sum lambda_i*gi^r;
*/
intrinsic PowerCoordinatesQuotientRing(A::RngMPolRes, P::RngMPol, I::RngMPol, gens::[RngMPolResElt], c::RngMPolResElt, r::RngIntElt) -> RngIntElt, SeqEnum[RngMPolElt]
	{}
	if r eq 0 then
		lambda := [A!0 : _ in [1..#gens]];
		lambda[1] := A!1;
		return 0, lambda;
	end if;
	mm, mu := PowerCoordinatesQuotientRing(A, P, I, gens, c);
	k, lambda := PowerDecomposition(mu, gens, r);
	m := mm*k;
	assert3 c^m eq &+[lambda[i]*gens[i]^r : i in [1..#gens]];
	return m, lambda;
end intrinsic;


r_tradeoff := 10000000;

intrinsic GetRTradeoff() -> RngIntElt
	{}
	return r_tradeoff;
end intrinsic;

intrinsic TradeoffPowerCoordinatesQuotientRing(A::RngMPolRes, P::RngMPol, I::RngMPol, gens::[RngMPolResElt], c::RngMPolResElt, r::RngIntElt) -> RngIntElt, SeqEnum[RngMPolElt]
	{}
	// "hi";
	if r eq 0 then
		lambda := [A!0 : _ in [1..#gens]];
		lambda[1] := A!1;
		return 0, lambda;
	end if;
	if r le r_tradeoff then
		// "hi1";
		return PowerCoordinatesQuotientRing(A, P, I, [g^r : g in gens], c);
	else
		// "hi2";
		p := PrimeDivisors(r)[1];
		// r; p;
		rr := Integers()!(r/p);
		new_gens := [g^rr : g in gens];
		m, lambda := PowerCoordinatesQuotientRing(A, P, I, new_gens, c, p);
		assert3 c^m eq &+[lambda[i]*gens[i]^r : i in [1..#gens]];
		"ret";
		return m, lambda;
	end if;
end intrinsic;



//////////////////////////////////////////////////////
//////////////////////////////////////////////////////
//////////////////////////////////////////////////////
//////////////////////////////////////////////////////
//////////////////////////////////////////////////////
//////////////////////////////////////////////////////
//////////////////////////////////////////////////////
//////////////////////////////////////////////////////
//////////////////////////////////////////////////////
//////////////////////////////////////////////////////

  function RowDeg(x) 
    return Maximum([Degree(y) : y in Eltseq(x)]);
  end function;

intrinsic ReduceMod(M::Mtrx, N::Mtrx) -> Mtrx, Mtrx
  {}
//   [RowDeg(N[i]) : i in [1..Nrows(N)]];
  N := Reduce(N);
//   [RowDeg(N[i]) : i in [1..Nrows(N)]];
  RemoveZeroRows(~N);

  NrowsMold := Nrows(M);

  M := VerticalJoin(M, N);

  k := CoefficientRing(M);
  require Type(k) eq RngUPol :
    "Matrix must be over a rational function field or a univariate polynomial ring";

//   function RowDeg(x) 
//     return Maximum([Degree(y) : y in Eltseq(x)]);
//   end function;
  function CoefAt(x, d)
	if d lt 0 then
		return(Vector([0 : _ in [1..Ncols(M)]]));
	else
	    return Vector([Coefficient(y, d) : y in Eltseq(x)]);
	end if;
  end function;

  repeat
    d := func<|[RowDeg(M[i]) : i in [1..Nrows(M)]]>();
    m := func<|Matrix([CoefAt(M[i], d[i]) : i in [1..Nrows(M)]])>();
    n := NullspaceMatrix(m);
//    "M:", M, "d:", d, "m:", m, "m:", n;
    for j in [1..Minimum(Nrows(n), 1)] do
//      "doing ", j, ":", n[j];
      s := func<|[i : i in [1..Nrows(m)] | n[j][i] ne 0]>();
      mx, p := Maximum([d[ss] : ss in s]);
      p := s[p];
	  if p gt NrowsMold or #s eq 1 then
  		  return Matrix(M[1]);
	  end if;
//      "mx:", mx, p;
      for ss in s do
        if ss ne p then
          AddRow(~M, n[j][ss]/n[j][p]*k.1^(mx-d[ss]), ss, p);
        end if;
      end for;
    end for;
//    "M now:", M;
  until Nrows(n) eq 0;
  return Matrix(M[1]);
end intrinsic;


intrinsic RepMat(kx::RngUPol, a::RngMPolResElt, n::RngIntElt, A::RngMPolRes, P::RngMPol, I::RngMPol) -> AlgMatElt
	{}
	Mult := [a*A.1^i : i in [0..n-1]];
	BasisRep := [ StandardBasisRepresentation(u,n,P,I) : u in Mult ];
	BasisRepkx := [ [ Evaluate(mm, [0, kx.1]) : mm in m ] : m in BasisRep ];
	return Matrix(BasisRepkx);
end intrinsic;

intrinsic RepMat(kx::RngUPol, a::RngMPolResElt, n::RngIntElt, A::RngMPolRes) -> AlgMatElt
	{}
	Mult := [a*A.1^i : i in [0..n-1]];
	BasisRep := [ StandardBasisRepresentation(u,n) : u in Mult ];
	BasisRepkx := [ [ Evaluate(mm, [0, kx.1]) : mm in m ] : m in BasisRep ];
	return Matrix(BasisRepkx);
end intrinsic;


intrinsic CoverGCD(U::SeqEnum, n::RngIntElt, A::RngMPolRes, P::RngMPol, I::RngMPol) -> SeqEnum
	{}
	// printf "hi";
	// &+U eq 1 or &+U eq 2;
	// U;
	if &+U eq 1 then
		return [A!1 : _ in U];
	elif &+U eq 2 then
		return [A!(1/2) : _ in U];
	end if;
	// #U;

	kx := PolynomialRing(BaseRing(A));
	MatList := &cat[ Eltseq(RepMat(kx,u,n,A,P,I)) : u in U ];
	M := Matrix(kx, n, MatList);
	H, P := HermiteForm(M); // P*M eq H
	// R, P1 := Reduce(M);
	// H, P2 := HermiteForm(R);
	// P := P2*P1;
	assert3 H[1] eq IdentityMatrix(kx,n)[1];
	PP := P;
	for i in [1..n] do
		RemoveRow(~PP,1);
	end for;
	RP := ReduceMod(Matrix(P[1]), PP);
	// RowDeg(P[1]); RowDeg(RP[1]);
	assert (RP*M)[1][1] eq 1;
	coeffs := Eltseq(RP[1]);
	partcoeffs := Partition(coeffs, n);
	elts := [ BasisRepToElt([Evaluate(cc, A.2) : cc in c], A) : c in partcoeffs ];
	assert seq_to_elt(U, elts) eq 1;
	return elts;
end intrinsic;

/*
Given:
	- M, U in kx^nxn
Return:
	- a kx-basis of {a in kx^n : M*a in RowSpace(U)}
*/
// ChatGPT, my changes such that it works...
intrinsic PreimageRowSpace(M::AlgMatElt, U::AlgMatElt) -> SeqEnum
	{}
    // M and U: matrices over univariate polynomial ring k[x], dimension n×n
    assert (Nrows(M) eq Ncols(M)) and (Nrows(U) eq Ncols(U));
    n := Nrows(M);


    // Build the combined augmented matrix [ M | -U ]
    big := HorizontalJoin(M, -U);

    // Get the nullspace over R
    N := NullSpace(Transpose(big));

    // Project onto the first n coordinates and store as Rows in matrix
    basis_a := Matrix([ [ v[i] : i in [1..n] ] : v in Basis(N) ]);

    return basis_a;
end intrinsic;


/*
Given:
	- A, B matrices over the univariate Polynomial ring with the same number c of columns
Calculate
	- C a matrix with c columns, such that the rows of C are a basis of RowSpace(A) \cap RowSpace(B)
*/
intrinsic RowSpaceIntersection(A::Mtrx, B::Mtrx) -> Mtrx
	{}
	return Matrix(Basis(RowSpace(A) meet RowSpace(B)));
end intrinsic;

// // The same for multiple matrices:
// intrinsic RowSpaceIntersection(A::[Mtrx]) -> Mtrx
// 	{}
// 	return Matrix(Basis(&meet A));
// end intrinsic;


intrinsic PrincipalIdeal(a::RngElt) -> .
	{}
	return ideal<Parent(a) | a >;
end intrinsic;

/*
Given:
	- a linear system a = u * M
		. a: 1*n, given over k[x]
		. M: n*n, given over k[x], full rank
		. u: 1*n, wanted, but u is allowed over k[x,x^-1]
return:
	- u over k[x], r a positive integer such that u/x^r solves a = u * M
Theory:
	- Diss
*/
intrinsic SolveOverKxxinv(M::Mtrx, a::Mtrx) -> Mtrx
	{}
	H := HermiteForm(M);
    r := &+[FactorPolynomialVariablePower(H[i,i]) : i in [1..Nrows(H)]];
	u := Solution(M, Parent(H[1,1]).1^r*a);
	return u, r;
end intrinsic;


// ChatGPT
intrinsic AbelianDecompositionString(G) -> MonStgElt
    {}
    inv := AbelianInvariants(G);
    
    torsion := [];
    free_rank := 0;
    
    for n in inv do
        if n eq 0 then
            free_rank +:= 1;
        else
            Append(~torsion, Sprintf("\\Z/%o", n));
        end if;
    end for;
    
    parts := torsion;
    
    for i in [1..free_rank] do
        Append(~parts, "\\Z");
    end for;
    
    if #parts eq 0 then
        return "0";
    end if;
    
    return Join(parts, " \\times ");
end intrinsic;

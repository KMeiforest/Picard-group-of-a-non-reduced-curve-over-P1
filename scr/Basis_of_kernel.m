////////////////////////////////////////////////////////////////////
//                                                                //
//                        Old stuff                               //
//                                                                //
////////////////////////////////////////////////////////////////////

// helper_functions

function seq_to_elt( B, v )
	assert #B eq #v;
	if #B eq 0 then
		return 0;
	end if;
	return &+ [ v[i] * B[i] : i in [1..#B] ];
end function;

function comp_seq(A,B,P);
	assert #A eq #B;
	r := true;
	for i in [1..#A] do
		r := r and (P!A[i] eq P!B[i]);
	end for;
	return r;
end function;

// given an element a in k(t), return true if a in k[t^-1], and false otherwise
function in_ktm1(a)
	k := BaseRing(Parent(a));
	kt<t> := PolynomialRing(k);
	D := Denominator(a);
	ret := (D eq t^Degree(D)) and (Degree(kt!(a*D)) le Degree(D));
	return ret;
end function;


function is_linearly_independent(A,B)
	_, v := VectorSpace(A);
	return #B eq Rank(Matrix([v(A!b) : b in B]));
end function;

//given a in A, calculate the coordinates with respect to B, 
function coordinates(B,a,A);
	_,v := VectorSpace(A);
	M := Transpose(Matrix([ v(b) : b in B]));
	// b := vec_to_mat(v(a),Parent(a));
	b := Transpose(Matrix(v(a)));
	u := M^-1*b;
	us := [u[i,1] : i in [1..NumberOfRows(u)]];
	// assert A!a eq A!(&+ [B[i] * u[i,1] : i in [1..#B]]);
	assert A!a eq A!seq_to_elt(B,us);
	return us;
end function;

// given f = c*s^n (with n positive or negative), return c;
function LC(f)
	k := BaseRing(Parent(f));
	kt := PolynomialRing(k);
	if (f in kt) then
		return LeadingCoefficient(kt!f);
	else
		return k!(f*Denominator(f));
	end if;
end function;


// tests if A = B*M, with A,B systems, and M transforation matrix
function transformation_Matrix_test(A,B,M,P)
	return comp_seq([seq_to_elt(B,[M[i,j] : i in [1..NumberOfRows(M)]]) : j in [1..NumberOfRows(M)]],A,P);
end function;

// interprets B as row vector and return B*M;
function fam_multiplication(B,M)
	return [seq_to_elt(B,[M[i,j] : i in [1..NumberOfRows(M)]]) : j in [1..NumberOfColumns(M)]];
end function;


// given x, calculate the coordinates with respect to B
// basically the function coordinates, but returns a matrix, not a sequence
// I am not certain if things will break if I edit the original coordinates
function coordinates_as_matrix(B,a,A)
	u := coordinates(B,a,A);
	um := Transpose(Matrix([u]));
	return um;
end function;

// given a vector v =(x1,...,xn), return the sequence [x1,...,xn]
function vec_to_seq(v);
	return [v[i] : i in [1..Degree(Parent(v))]];
end function;

// takes in an f \in k[s,s^-1] \subset k(s), and returns f(s^-1)
function invert_s_in_Laurent_Polynomial(f)
	if f eq 0 then
		return 0;
	else
		k := BaseRing(Parent(f));
		kss<ss> := RationalFunctionField(k);
		n := Numerator(f);
		d := Denominator(f);
		// f = n/d
		assert d eq ss^Degree(d);
		// ensures f \in k[s,s^-1]
		C := Coefficients(n);
		// n = c_0 s^0 + ... + c_r s^r
		nsi := seq_to_elt([ss^(-i+1) : i in [1..#C]],C);
		// n(s^-1) = c_0 s^0 + ... c_r s^-r
		fsi := d * nsi;
		// f(s^-1) = n(s^-1) * a^-1*s^D
		return fsi;
	end if;
end function;

// does the same thing as inverse_s_in_Laurent_Polynomial, but for a sequence
function invert_s_in_Laurent_Polynomial_sequence(v)
	return [ invert_s_in_Laurent_Polynomial(f) : f in v];
end function;

// takes f \in k[s,s^-1][x1,...,xn] (given over k(s)), and returns f(s^-1,x1,....,xn)
function invert_s_in_Polynomial_over_Laurent(f);
	return seq_to_elt(Monomials(f),invert_s_in_Laurent_Polynomial_sequence(Coefficients(f)));
end function;

// does the same thing as invert_s_in_Polynomial_over_Laurent, but for a sequence
function invert_s_in_Polynomial_over_Laurent_sequence(v);
	return [ invert_s_in_Polynomial_over_Laurent(f) : f in v];
end function;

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

Theoretical Background: Diss, at the moment 'algebra_lemmata', maybe I will move it to 'H1_of_curves_over_P1'
There I work with columns, here with rows
*/
function intersection_of_laurent_module_to_polynomial_ring(M)
	ks := Parent(M[1,1]); // k(s)
	k := BaseRing(ks);
	kt<t> := PolynomialRing(k);
	
	d := Denominator(M);
	assert d eq t^Degree(d);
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
end function;

/*
Given
	- f = \sum_j a_j s^j in k[s,s^-1] \subset k(s)
	- i \in Z
Return
	- a_i
*/
function Laurent_Coefficient(f,i)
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
end function;

/*
Given f = sum_{j = n}^m a_j a^j, with an != 0, am != 0, return m, n.
If f = 0, return 0,0
*/
function Laurent_Degree(f)
	if f eq 0 then
		return 0,0;
	else
		d := Denominator(f);
		n := Numerator(f);
		ns := factor_t_out(n);
		return Degree(n) - Degree(d), -Degree(d) + Degree(n) - Degree(ns);
	end if;
end function;

/*
Given a laurent-polynomial f = sum_j a_j s^j, return sum_{j >= i} a_j s^j if direction >0, and sum_{j <= i} a_j s^j if direction <= 0
*/
function cut_laurent_polynomial(f, i, direction)
	P := Parent(f);
	g := 0;
	m,n := Laurent_Degree(f);
	if direction gt 0 then
		for j in [i..m] do
			g := g + Laurent_Coefficient(f,j)*P.1^j;
		end for;
	else
		for j in [-i..-n] do
			g := g + Laurent_Coefficient(f,-j)*P.1^-j;
		end for;
	end if;
	return g;
end function;


/*
For lambda in a Q-algebra, and n a non-negative integer, return lambda*(lambda-1)*...*(lambda-n+1)/n!, and 1 for n = 0
*/
function extended_Binomial(lambda,n)
	if n eq 0 then
		return 1;
	else
		return lambda/n*extended_Binomial(lambda-1,n-1);
	end if;
end function;

/*
Given a Q-algebra A, 1 + sqrt(0) becomes an A-algebra via (1 + b)^lambda := 1 + sum_i=1^inf binom(lambda,i) b^i
This function calculates this.
The input a is 1+b
*/
function scalar_multiplication_1_plus_nilpotent(a,lambda)
	b := a-1;
	i := 1;
	bi := b;
	ret := 1;
	while bi ne 0 do
		ret := ret + extended_Binomial(lambda, i)*bi;
		bi := bi*b;
		i := i + 1;
	end while;
	return ret;
end function;

/*
Does the same as scalar_multiplication_1_plus_nilpotent, but takes a in P as input and output
where P is the polynomial ring, of which A is a quotient...
*/
function scalar_multiplication_1_plus_nilpotent_A(P,A,a,lambda)
	return P!scalar_multiplication_1_plus_nilpotent(A!a,lambda);
end function;

/*
Given
	- A as in scalar_multiplication_1_plus_nilpotent
	- a array of ai in A
	- lambda array in k
Return
	- prod a[i]^lambda[i]
*/
function scalar_linear_combination_1_plus_nilpotent(a,lambda)
	assert #a eq #lambda;
	if #a eq 0 then
		return 1;
	else
		ret_array := [scalar_multiplication_1_plus_nilpotent(a[i],lambda[i]) : i in [1..#a]];
		return &* ret_array;
	end if;
end function;

/*
Does the same as scalar_linear_combination_1_plus_nilpotent, but takes a in P as input and output
where P is the polynomial ring, of which A is a quotient...
*/
function scalar_linear_combination_1_plus_nilpotent_A(P,A,a,lambda)
	return P!scalar_linear_combination_1_plus_nilpotent([A!aa : aa in a],lambda);
end function;

/*
Given 
	- a = s^i*u*r in k[s,s^-1][x1,...,xn] (user has to ensure that a is in that form)
Return
	- i in Z,
	- u in k
	- r, such that r - 1 in <x1,...,xn>
*/
function decompose_polynomial_element(a)
	B := BaseRing(Parent(a));
	us := MonomialCoefficient(a,1);
	i := Laurent_Degree(us);
	u := Laurent_Coefficient(us,i);
	assert u ne 0;
	r := a*B.1^-i*u^-1;
	return i,u,r;
end function;

///////////////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////////////

// Berechnung_Schnitt_functions

// given a 1xn Matrix M in k[t] , return U in k[t] with determinant 1, such that M*U = [a 0...0] (with a the GCD of the first line)
// if M = 0, return the identy Matrix
function clean_line(M)
	kt := Parent(M[1,1]);
	n := NumberOfColumns(M);
	if n eq 1 then
		return IdentityMatrix(kt,n);
	elif n eq 2 then
		if M eq Matrix(kt,1,2,[0,0]) then
			return IdentityMatrix(kt,2);
		else
			d,a,b := XGCD(M[1,1],M[1,2]);
			return Matrix(kt,2,2,[a,-M[1,2]/d,b,M[1,1]/d]);
		end if;
	else
		M2 := Matrix(kt,1,n-1,[M[1,i] : i in [2..n]]);
		U2 := clean_line(M2);
		U3 := clean_line(Matrix(kt,1,2,[M[1,1],(M2*U2)[1,1]]));
		return DiagonalJoin(IdentityMatrix(kt,1),U2)*DiagonalJoin(U3,IdentityMatrix(kt,n-2));
	end if;
end function;

// given a square matrix M in k[t] such that det(M)=t^r
// if state = 1 return P in k[t^-1]^{n x n} (eig k(t)), Q in k[t]^{n x n} such that PMQ=N=diag(t^{ri}) with ri integers
// and else return P over k[t^-1],Q over k[t], N over k[t] with PMQ = N = 
// [s^e1 0 ... 0
// ...
// ci 0 ... s^ei ...0
// ...]
// where ci in k[t], and ci has only terms with s^j, with j > e1
// see Hazewinkel_Matrin-Grothendiecks_theorem
function diagh(M,state)
	N := M;
	kt := Parent(M[1,1]);
	k := BaseRing(kt);
	t := kt.1;
	assert Determinant(M) eq t^Degree(Determinant(M));
	n := NumberOfRows(M);
	ks := RationalFunctionField(k);
	assert n eq NumberOfColumns(M);
	P := IdentityMatrix(ks,n);
	Q := IdentityMatrix(kt,n);
	if state eq 1 then
		if n eq 1 then
			return P,N,Q;
		end if;
		fertig := false;
		while not fertig do
			Pn,N,Qn := diagh(N,2);
			P := Pn*P;
			Q := Q*Qn;
			max, pos := Maximum([Degree(N[i,i]) : i in [1..n]]);
			// N;
			// [N[i,i] : i in [1..n]];
			// max, pos;
			if pos eq 1 then
				fertig := true;
			else
				N := SwapRows(N,1,pos);
				N := MultiplyRow(N,-1,1);
				P := SwapRows(P,1,pos);
				P := MultiplyRow(P,-1,1);
			end if;
		end while;
		e := [Degree(N[i,i]) : i in [1..n]];
		for i in [2..n] do
			C := Coefficients(kt!(N[i,1]));
			for j in [1..#C] do
				N := AddColumn(N,-C[j]*ks.1^(-e[i]+j-1),i,1);
				Q := AddColumn(Q,-C[j]*ks.1^(-e[i]+j-1),i,1);				
			end for;
		end for;
		return P,N,Q;
	else
		Q := clean_line(Matrix(kt,1,n,[N[1,i] : i in [1..n]]));
		N := N*Q;
		Ncut := Transpose(Matrix(kt,n-1,n-1,[N[i,j] : i in [2..n], j in [2..n]]));
		Pcut,_,Qcut := diagh(Ncut,1);
		N := DiagonalJoin(IdentityMatrix(ks,1),Pcut)*N*DiagonalJoin(IdentityMatrix(kt,1),Qcut);
		P := DiagonalJoin(IdentityMatrix(ks,1),Pcut)*P;
		Q := Q*DiagonalJoin(IdentityMatrix(kt,1),Qcut);
		e1 := Degree(N[1,1]);
		D := LCM([Denominator(N[i,1]) : i in [2..n]]);
		d := Degree(D);
		ND := MultiplyColumn(N,D,1);
		N := ChangeRing(N,ks);
		for i in [2..n] do
			C := Coefficients(kt!(ND[i,1]));
			for j in [1..Minimum(d+e1+1,#C)] do
					N := AddRow(N,-C[j]*ks.1^(-e1+j-1-d),1,i);
					P := AddRow(P,-C[j]*ks.1^(-e1+j-1-d),1,i);
			end for;
		end for;
		assert P*M*Q eq N;
		N := ChangeRing(N,kt);
		return P,N,Q;
	end if;
end function;

// given a square Matrix M over K[t,t^-1] \subset k(t) such that det(M) = t^m, return matrices P over k[t^-1], Q over k[t] with determinant 1 and integers ri with ri \geq ri+1 such that P*M*Q = diag(t^ri)
function diag(M)
	k := BaseRing(Parent(M[1,1]));
	kt<t> := PolynomialRing(k);
	n := NumberOfRows(M);
	D := LCM([Denominator(M[i,j]) : i in [1..n], j in [1..n]]);
	d := Degree(D);
	assert D eq t^d;
	P,N,Q := diagh(ChangeRing(D*M,kt),1);
	r := [Degree(N[i,i])-d : i in [1..n]];
	return P,Q,r;
end function;

intrinsic DiagonaliseMatrixHazewinkel(M::Mtrx) -> Mtrx, Mtrx, SeqEnum[RngIntElt]
	{}
	d := Determinant(M);
	c := d / Parent(M[1,1]).1^(LaurentDegree(d));
	assert IsLaurent(c);
	assert Degree(c) eq 0;
	MM := MultiplyRow(M,c^-1,1);
	P, Q, r := diag(MM);
	MultiplyColumn(~P, c^-1, 1);
	return P, Q, r;
end intrinsic;


// if type = 1, test if the given system B of A is a k[s]-basis, i.e. if it is linearly idependent and closed under multiplication
// if type = 2, test if it is a k[s^-1]-basis
function is_basis(A,B,type)
	ks := BaseRing(A);
	s := ks.1;
	k := BaseRing(ks);
	kt<t> := PolynomialRing(k);
	lin_independent := is_linearly_independent(A,B);
	mult_abb := true;
	relation := [];
	if lin_independent then
		_, v := VectorSpace(A);
		for i,j in [1..#B] do
			coor := coordinates(B,B[i]*B[j],A);
			for c in coor do
				if ((not (c in kt)) and type eq 1) or ((not in_ktm1(c)) and type eq 2) then
					mult_abb := false;
					relation := [i,j];
					break i;
				end if;
			end for;
		end for;
	end if;
	
	return lin_independent and mult_abb, lin_independent, relation;
end function;

/*
Given
	- A k[s,s^-1]-algebra
	- B0, B8 k[s,s^-1] bases of A, such that
		. B0 is a k[s]-basis of k[s][B0]
		. B8 is a k[s^-1]-basis of k[s^-1][B8]
Return
	- C0, C8, r such that
		. C0 = B0*M0 for an invertible k[s]-matrix
		. C8 = B8*M8 for an invertible k[s^-1]-matrix
		. C0 = C8*diag(s^r)
*/
function diag_bases(B0,B8,A)

	if not #B0 eq Dimension(A) then
		"k[B0] is not A";
		error "ERROR";
	end if;
	if not #B8 eq Dimension(A) then
		"k[B8] is not A";
		error "ERROR";
	end if;
	if not is_basis(A,B0,1) then
		_, lin_ind,rel := is_basis(A,B0,1);
		if not lin_ind then
			"B0 is not linearly independent";
		else
			"B0 is not closed under multiplication. B0[i]*B0[j] has the following coordinates:";
			rel;
			coordinates(B0,B0[rel[1]]*B0[rel[2]],A);
		end if;
		return "ERROR";
	end if;
	if not is_basis(A,B8,2) then
		_, lin_ind,rel := is_basis(A,B8,2);
		if not lin_ind then
			"B8 is not linearly independent";
		else
			"B8 is not closed under multiplication. B8[i]*B8[j] has the following coordinates:";
			rel;
			coordinates(B8,B8[rel[1]]*B8[rel[2]],A);
		end if;
		return "ERROR";
	end if;
	ks := BaseRing(A);
	k := BaseRing(ks);
	kt<t> := PolynomialRing(k);
	Pol := Parent(B0[1]);
	V, v := VectorSpace(A); 
	S := [ Pol!(x @@ v) : x in Basis(V) ];
	// Transformation matrices, B0 = S*M0, B8 = S*M8, B0 = B8*T, alterting the basis with units such that the Determinant of the transformation matrices is s^n
	M0 := Transpose(Matrix([ v(b) : b in B0]));
	// B0[#B0] := B0[#B0]*LeadingCoefficient(kt!Determinant(M0))^-1;
	B0[#B0] := B0[#B0]*LC(Determinant(M0))^-1;
	M0 := Transpose(Matrix([ v(b) : b in B0]));
	assert transformation_Matrix_test(B0,S,M0,A);
	M8 := Transpose(Matrix([ v(b) : b in B8]));
	//B8[#B8] := B8[#B8]*k!((Determinant(M8)*Denominator(Determinant(M8)))^-1);
	B8[#B8] := B8[#B8]*LC(Determinant(M8))^-1;
	M8 := Transpose(Matrix([ v(b) : b in B8]));
	assert transformation_Matrix_test(B8,S,M8,A);
	T := M8^-1*M0;
	assert transformation_Matrix_test(B0,B8,T,A);
	// i.e. B0 = B8*T, the conventrion is the same as in the diss
	P,Q,r := diag(T);
	// P*T*Q = diag(s^r)
	C0 := fam_multiplication(B0,Q);
	// C0 = B0*Q
	C8 := fam_multiplication(B8,P^-1);
	// C8 = C8*P^-1
	// C0 = B0*Q = B8*T*Q = B8*P^-1*P*T*Q = C8*diag(s^r)

	return C0,C8,r;
end function;


/*
Given
	- A k[s,s^-1]-algebra
	- B0, B8 k[s,s^-1] bases of A, such that
		. B0 is a k[s]-basis of k[s][B0]
		. B8 is a k[s^-1]-basis of k[s^-1][B8]
Return
	- a k basis of k[s][B0] \cap k[s^-1][B8]
Theory
	- H1_of_curves_over_P1
*/
function calculate_intersection(B0,B8,A)
	C0,C8,r := diag_bases(B0,B8,A);
	ks := BaseRing(A);
	Pol := Parent(B0[1]);
	
	ret := [];
	for i in [1..#r] do
		for j in [0..-r[i]] do
			ret := ret cat [Pol!A!(ks.1^j*C0[i])];
		end for;
	end for;
	
	// ???
	// ret := [];
	// for i in [1..#r] do
		// if r[i] eq 0 then
			// ret := ret cat [Pol!A!C0[i]];
		// end if;
	// end for;
	
	// aufpassen, wenn r negativ
	
	// N0 := Transpose(Matrix([ v(b) : b in C0]));
	// N8 := Transpose(Matrix([ v(b) : b in C8]));
	// N8^-1*N0;
	
	return ret;
end function;

/*
Given
	- A k[s,s^-1]-algebra
	- B0, B8 k[s,s^-1] bases of A, such that
		. B0 is a k[s]-basis of k[s][B0]
		. B8 is a k[s^-1]-basis of k[s^-1][B8]
	- This ..defines.. a curve X
Return
	- a k basis of H1(OX)
	- also C0,C8,r from diag_bases, which is used for the coordinate map
Theory
	- H1_of_curves_over_P1
*/
function calculate_H1(B0,B8,A)
	C0,C8,r := diag_bases(B0,B8,A);
	ks := BaseRing(A);
	Pol := Parent(B0[1]);
	
	ret := [];
	for i in [1..#r] do
		for j in [2..r[i]] do
			ret := ret cat [Pol!A!(ks.1^(-j+1)*C0[i])];
		end for;
	end for;
	
	return ret, C0, C8, r;
end function;

///////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////





///////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////

declare type H1OverP1;

declare attributes H1OverP1:
	kx,
	P,
    A,
	r_gen,
    B0,
    Binf,
    B, // basis of H1...
	BNX, // Basis of H1(NX) // I am scared to use this
	BNX_H1, // Basis of H1(NX)
	BNX0,
	BNX0_trafo,
    M,
	v,
	MatCoord,
    r,
	rNX;

intrinsic Copy(H::H1OverP1) -> H1OverP1
    {}
    HH := New(H1OverP1);
	HH`kx := H`kx;
	HH`P := H`P;
    HH`A := H`A;
    HH`B0 := H`B0;
    HH`Binf := H`Binf;
	if HasAttribute(H,"B") then
        HH`B := H`B;
    end if;
    if HasAttribute(H,"M") then
        HH`M := H`M;    
    end if;
	if HasAttribute(H,"v") then
        HH`v := H`v;
    end if;
	if HasAttribute(H,"MatCoord") then
        HH`MatCoord := H`MatCoord;
    end if;
    if HasAttribute(H,"r") then
        HH`r := H`r;    
    end if;
    if HasAttribute(H,"r_gen") then
        HH`r_gen := H`r_gen;    
    end if;
    if HasAttribute(H,"BNX") then
        HH`BNX := H`BNX;    
    end if;
    if HasAttribute(H,"rNX") then
        HH`rNX := H`rNX;    
    end if;
    if HasAttribute(H,"BNX0") then
        HH`BNX0 := H`BNX0;    
    end if;
    if HasAttribute(H,"BNX0_trafo") then
        HH`BNX0_trafo := H`BNX0_trafo;    
    end if;
    if HasAttribute(H,"BNX_H1") then
        HH`BNX_H1 := H`BNX_H1;    
    end if;
    return HH;
end intrinsic;

intrinsic Print(H::H1OverP1)
	{}
	printf "B0 = %o", ListToSting(H`B0);
	printf "\nBinf = %o", ListToSting(H`Binf);
	if HasAttribute(H, "B") then
		printf "\nB = %o", ListToSting(H`B);
	end if;
	if HasAttribute(H, "r") then
		printf "\nr = %o", ListToSting(H`r);
	end if;
end intrinsic;

/*
Given:
    - X a curve over P1
Do:
    - change the bases B0, Binf and M in such a way that M = diag(x^r), and still B0 = Binf * M
*/
intrinsic DiagonaliseBases(H::H1OverP1)
    {}
    H`B0, H`Binf, H`r := diag_bases(H`B0, H`Binf, H`A);
    H`M := DiagonalMatrix( [BaseRing(H`A).1^ri : ri in H`r] );
end intrinsic;

// a variant on 'coordinates'
intrinsic CoordinatesB0(H::H1OverP1,a::RngElt) -> SeqEnum
	{}
	if not HasAttribute(H, "v") then
		_, H`v := VectorSpace(H`A);
		H`MatCoord := Transpose(Matrix([ H`v(b) : b in H`B0]))^-1;
	end if;
	// b := vec_to_mat(v(a),Parent(a));
	b := Transpose(Matrix(H`v(a)));
	u := H`MatCoord*b;
	us := [u[i,1] : i in [1..NumberOfRows(u)]];
	// assert A!a eq A!(&+ [B[i] * u[i,1] : i in [1..#B]]);
	assert2 a eq seq_to_elt(H`B0,us);
	return us;
end intrinsic;

// /*
// Given
//     - A, A0 = k[x][B0], Ainf = k[x^-1][Binf]
//         . U is the standard cover
// Calculate
//     - a basis B of A / (A0 + Ainf)
// */
intrinsic CalculateBasis(~H::H1OverP1)
    {}
	if not HasAttribute(H, "B") then
		if not HasAttribute(H, "M") then
			DiagonaliseBases(H);	
		end if;
		ret := [];
		for i in [1..#H`r] do
			for j in [2..H`r[i]] do
				ret := ret cat [H`kx.1^(-j+1)*H`B0[i]];
			end for;
		end for;
		H`B := ret;
	end if;
end intrinsic;

intrinsic CoordinatesBinf(H::H1OverP1,a::RngElt) -> SeqEnum
	{}
	u0 := CoordinatesB0(H,a);
	uinf := [ u0[i]*H`kx.1^(H`r[i]) : i in [1..#u0] ];
	assert2 a eq seq_to_elt(H`Binf, uinf);
	return uinf;
end intrinsic

// ChatGPT, with my improvements
function poly_reps(L, H)
	return [ToUnivariate(H`P!H`A!p) : p in L ];
end function;

function inverter_helper(p)
	if p eq 0 then
		return 0;
	end if;

	p := Coefficients(p)[1];
	return InvertLaurentPolynomial(Numerator(p) / Denominator(p));
end function;

function poly_reps_invert(L, H)
	return [inverter_helper(H`P!H`A!(p)) : p in L ];
end function;

intrinsic CalculateBasisNX(~H::H1OverP1)
	{}
	CalculateBasis(~H);
	if not HasAttribute(H, "BNX_H1") then
		r_gen := H`A!(H`r_gen);
		gen_system_NX0 := [ r_gen*b : b in H`B0 ];
		trans_mat0 := Matrix(PolynomialRing(BaseField(H`kx)), [poly_reps(CoordinatesB0(H, b), H) : b in gen_system_NX0]);
		// // gen_system_NX0 = B0*Transpose(trans_mat0)
		herm_form0, PP0 := HermiteForm(trans_mat0);
		// // PP*trans_mat eq H
		
		gen_system_NXinf := [ (r_gen/H`kx.1^4) * b : b in H`Binf ];

		// [poly_reps_invert(CoordinatesBinf(H, b), H) : b in gen_system_NXinf];

		trans_matinf := Matrix(PolynomialRing(BaseField(H`kx)), [poly_reps_invert(CoordinatesBinf(H, b), H) : b in gen_system_NXinf]);

		herm_forminf_inv, PPinf_inv := HermiteForm(trans_matinf);
		assert2 Rank(herm_form0) eq Rank(herm_forminf_inv);

		for i in [(Rank(herm_form0) + 1)..NumberOfRows(herm_form0)] do
			RemoveRow(~herm_form0, (Rank(herm_form0) + 1));
			RemoveRow(~herm_forminf_inv, (Rank(herm_form0) + 1));
		end for;

		herm_forminf := Matrix([InvertLaurentPolynomialSequence(CoerseList(H`kx, Eltseq(row))) : row in Rows(herm_forminf_inv)]);
		PPinf := Matrix([InvertLaurentPolynomialSequence(CoerseList(H`kx, Eltseq(row))) : row in Rows(PPinf_inv)]);


		// herm_form0_A := Matrix([ CoerseList(H`A, Eltseq(row)) : row in Rows(herm_form0) ]);
		B_NX0 := [ seq_to_elt(H`B0, Eltseq(row)) : row in Rows(herm_form0) ];
		B_NXinf := [ seq_to_elt(H`Binf, Eltseq(row)) : row in Rows(herm_forminf) ];
		// B_NXinf := [seq_to_elt(H`Binf, InvertLaurentPolynomialSequence(CoerseList(H`kx, Eltseq(row)))) : row in Rows(herm_forminf)];
		// B_NX0 := FamilyMultiplication(H`B0, Transpose(herm_form0));

		// we want a matrix M, such that B_NX0 =  B_NXinf * M
		M_list := [];
		for i in [1..#B_NX0] do
			u := CoordinatesBinf(H, B_NX0[i]);
			uu := InvertLaurentPolynomialSequence(u);
			max_den := Maximum( [Degree(Denominator(uu_elt)) : uu_elt in uu] );
			pol := PolynomialRing(BaseField(H`kx));
			uu := [ pol!(uu_elt*pol.1^max_den) : uu_elt in uu ];

			// Solution(A,b)*A eq b
			Append(~M_list,[ H`kx.1^max_den*ss : ss in InvertLaurentPolynomialSequence(CoerseList(H`kx, Eltseq(Solution(herm_forminf_inv, Matrix(pol, 1, #uu, uu)))))]);
		end for;
		M := Matrix(H`kx, M_list);

		P2,_, rNX := diag(M);
		assert P2 eq IdentityMatrix(H`kx, NumberOfRows(P2)); // I dont really know why this is always true, but it makes things slightly easier...
		// Otherwise, we need to change B_NX0 by P2...
		// for i in [1..#B_NX0] do
		// 	B_NX0[i] * H`kx.1^-rNX[i] eq B_NXinf[i];
		// end for;
		H`BNX0 := B_NX0;
		H`BNX0_trafo := herm_form0;
		H`rNX := rNX;


		ret := [];
		for i in [1..#rNX] do
			for j in [2..rNX[i]] do
				ret := ret cat [H`kx.1^(-j+1)*B_NX0[i]];
			end for;
		end for;
		H`BNX_H1 := ret;
	end if;
end intrinsic;


intrinsic CoordinateMapNX(H::H1OverP1, a::RngMPolResElt) -> SeqEnum, RngMPolResElt, RngMPolResElt
	{}
	if not HasAttribute(H,"BNX_H1") then
		CalculateBasisNX(~H);
	end if;
	c := CoordinatesB0(H, a);

	pol := PolynomialRing(BaseField(H`kx));
	// Solution(A,b)*A eq b
	max_den := Maximum([Degree(Denominator(cc)) : cc in c]);
	c := Eltseq(Solution(H`BNX0_trafo, Matrix(pol, 1, #c, [cc*pol.1^max_den : cc in c])));
	c := [cc*H`kx.1^-max_den : cc in c];
	assert2 seq_to_elt(c, H`BNX0) eq a;

	lambda := [];
	r := H`rNX;
	for i in [1..#r] do
		for j in [2..r[i]] do
			lambda := lambda cat [ BaseRing(H`kx)!Laurent_Coefficient(c[i],-j+1)];
		end for;
	end for;
	
	a0 := seq_to_elt(H`BNX0, [cut_laurent_polynomial(c[i],0,1) : i in [1..#r] ]);
	a8 := seq_to_elt(H`BNX0, [cut_laurent_polynomial(c[i],-Maximum(r[i],1),-1) : i in [1..#r] ]);

	assert2 a eq (a0 + a8 + seq_to_elt(H`BNX_H1,lambda));
	return lambda, a0, a8;
end intrinsic;




/*
Given
	- H
	- a in A (given as an element of the polynomial ring???)
Return
	- lambda in k^#H, such that a = sum_i lambda[i]*H[i] in H1(OX)
	- a0 in A0, A8 in A8 with a = sum_i lambda[i]*H[i] in H1(OX) + a0 + a8 
Theory: H1_of_curves_over_P1
Test:
X := CreateEllipticCurveOverP1(Rationals(),1,1 : Power := 3);
H := X`H;
A<y> := H`A;
kx<x> := BaseRing(A);
a := x^3*y + y + y^3/x^7+2*y/x;
CoordinateMapH1(H,a);
*/
intrinsic CoordinateMapH1Standard(H::H1OverP1, a::RngMPolResElt) -> SeqEnum, RngMPolResElt, RngMPolResElt
	{}
	if not HasAttribute(H,"B") then
		CalculateBasis(~H);
	end if;
	// c := coordinates(H`B0,H`P!a,H`A);
	c := CoordinatesB0(H, a); // is a little bit faster
	lambda := [];
	r := H`r;
	for i in [1..#r] do
		for j in [2..r[i]] do
			lambda := lambda cat [ BaseRing(H`kx)!Laurent_Coefficient(c[i],-j+1)];
		end for;
	end for;
	
	a0 := seq_to_elt(H`B0, [cut_laurent_polynomial(c[i],0,1) : i in [1..#r] ]);
	a8 := seq_to_elt(H`B0, [cut_laurent_polynomial(c[i],-Maximum(r[i],1),-1) : i in [1..#r] ]);

	assert2 a eq (a0 + a8 + seq_to_elt(H`B,lambda));
	return lambda, a0, a8;
end intrinsic;


////////////////////////////////////////////////////////////////////////////////////////////
////////////////////////////////////////////////////////////////////////////////////////////
////////////////////////////////////////////////////////////////////////////////////////////
////////////////////////////////////////////////////////////////////////////////////////////
////////////////////////////////////////////////////////////////////////////////////////////
////////////////////////////////////////////////////////////////////////////////////////////
////////////////////////////////////////////////////////////////////////////////////////////
////////////////////////////////////////////////////////////////////////////////////////////
////////////////////////////////////////////////////////////////////////////////////////////
////////////////////////////////////////////////////////////////////////////////////////////
////////////////////////////////////////////////////////////////////////////////////////////
////////////////////////////////////////////////////////////////////////////////////////////

declare type ProjectionBetweenH1;

declare attributes ProjectionBetweenH1:
	H1, H2, proj, BasisKernel, KernelMatrix, QKernelMatrix, a0Kernel, ainfKernel;

/*
Given
	- H1, H2, such that H1`P = H2`P
		. H1`A = P / I, H2`A = P / (I + J)
Return
	- the canonical Projection H1`A -> H2`A
*/
intrinsic CanonicalProjection( Proj::ProjectionBetweenH1 )
	{}
	// if not HasAttribute(Proj, "proj") then
		assert2 Proj`H1`P eq Proj`H2`P;
		Proj`proj := map< Proj`H1`A -> Proj`H2`A | a :-> Proj`H2`A!Proj`H2`P!a >;
	// end if;
end intrinsic;

intrinsic InKernel(Proj::ProjectionBetweenH1, a::RngMPolResElt) -> BoolElt
	{}
	lambda, _, _ := CoordinateMapH1Standard(Proj`H2, Proj`proj(a));
	in_kernel := &and[ lam eq 0 : lam in lambda ];
	return in_kernel;
end intrinsic;

intrinsic InA0(a::RngMPolResElt, H::H1OverP1) -> BoolElt
	{}
	Pol := PolynomialRing(BaseField(H`kx));
	return &and[ c in Pol : c in coordinates(H`B0,a,H`A)]; //slow but whatever
end intrinsic;

intrinsic InAinf(a::RngMPolResElt, H::H1OverP1) -> BoolElt
	{}
	return &and[ in_ktm1(c) : c in coordinates(H`Binf,a,H`A)]; //slow but whatever
end intrinsic;

// Careful: Proj`BasisKernel if not in the kernel of the C`s, but only the H`s
// Does that matter?
intrinsic BasisOfKernel(~Proj::ProjectionBetweenH1)
	{}
	if not HasAttribute(Proj, "BasisKernel") then
		CanonicalProjection(Proj);
		CalculateBasis(~Proj`H1);
		CalculateBasis(~Proj`H2);
		if Proj`H2`B eq [] then
			Kmat := IdentityMatrix(BaseField(Proj`H1`kx),#Proj`H1`B);

			a0L := [Proj`H1`A!0 : _ in #Proj`H1`B ];
			ainfL := [Proj`H1`A!0 : _ in #Proj`H1`B ];
		else
			// Calculate the representing matrix T of H1 -> H2
			lamL := []; a0L2 := []; ainfL2 := [];
			for i in [1..#Proj`H1`B] do
				lamL[i], a0L2[i], ainfL2[i] := CoordinateMapH1Standard(Proj`H2, Proj`proj(Proj`H1`B[i]) );
			end for;
			a0L := [Proj`H1`A!Proj`H1`P!l : l in a0L2];
			ainfL := [Proj`H1`A!Proj`H1`P!l : l in ainfL2];
			// TT := Matrix([CoordinateMapH1Standard(Proj`H2, Proj`proj(b) ) : b in Proj`H1`B]);
			// Writing the coordinates of H1`B as ROWS into a matrix
			T := Matrix(lamL);
			// assert T eq TT;			
			Kmat := Transpose(KernelMatrix(T));
		end if;
		Proj`BasisKernel := FamilyMultiplication(Proj`H1`B,Kmat);
		Proj`a0Kernel := FamilyMultiplication(a0L, Kmat);
		assert2 &and [InA0(a, Proj`H1) : a in Proj`a0Kernel];
		Proj`ainfKernel := FamilyMultiplication(ainfL, Kmat);
		assert2 &and [InAinf(a, Proj`H1) : a in Proj`ainfKernel];
		real_basis_kernel := Proj`BasisKernel - Proj`a0Kernel - Proj`ainfKernel;
		assert2 &and[ Proj`proj(b) eq 0 : b in real_basis_kernel ];

		Proj`BasisKernel := real_basis_kernel;
		// Now the basis is in the kernel between the Cs, not only the Hs

		assert3 &and[ InKernel(Proj, b) : b in Proj`BasisKernel ];

		_, Q := EchelonForm(Kmat);
		Proj`KernelMatrix := Kmat;

		for i in [NumberOfColumns(Kmat) + 1..NumberOfRows(Kmat)] do
			Q := RemoveRow(Q,NumberOfColumns(Kmat) + 1);
		end for;

		Proj`QKernelMatrix := Q;
	end if;
end intrinsic;

intrinsic BasisOfKernel(Proj::ProjectionBetweenH1) -> SeqEnum
	{}
	BasisOfKernel(~Proj);
	return Proj`BasisKernel;
end intrinsic;

/*
Given:
	- a in Proj`H1`A in the kernel of Proj`proj (upto the usual stuff)
Return
	- lambda in k^n, a0 in k[x][H1`B0], ainf in k[x^-1][H1`Binf], such that:
		- a = sum lambda[i] Proj`BasisKernel[i] + a0 + ainf
Test:
X := CreateEllipticCurveOverP1(Rationals(),1,1 : Power := 2);
Xred := LowerPower(X);
H := X`H;
Hred := Xred`H;

Proj := New(ProjectionBetweenH1);
Proj`H1 := H;
Proj`H2 := Hred;
DoCalculations(Proj);
A<yy> := Proj`H1`A;
kx<x> := Proj`H1`kx;
a := x*yy -2*x^-3*yy^2 + yy/x^4 - 1/2*yy*x^2 - 1/3*yy/x^5;
CoordinateMapKernelStandard(Proj, a);
*/
intrinsic CoordinateMapKernelStandard(Proj::ProjectionBetweenH1, a::RngMPolResElt) -> SeqEnum, RngMPolResElt, RngMPolResElt
	{}
	// BasisOfKernel( Proj );
	assert2 InKernel(Proj, a);

	c, a0, ainf  := CoordinateMapH1Standard(Proj`H1, a);

	if c eq [] then
		lambda := [];
	else
		cmat := Matrix(BaseField(Proj`H1`kx),#c,1,c);

		lambdamat := Proj`QKernelMatrix*cmat;
		lambda := vec_to_seq(Transpose(lambdamat)[1]);
	end if;

	a0 +:= seq_to_elt(lambda, Proj`a0Kernel);
	ainf +:= seq_to_elt(lambda, Proj`ainfKernel);

	assert2 a eq seq_to_elt(lambda, Proj`BasisKernel) + a0 + ainf ;

	return lambda, a0, ainf;
end intrinsic;

intrinsic DoCalculations(~Proj::ProjectionBetweenH1)
	{}
	CanonicalProjection(Proj);
	CalculateBasis(~Proj`H1);
	CalculateBasis(~Proj`H2);
	BasisOfKernel(~Proj);
end intrinsic;

intrinsic ProjH(H1::H1OverP1, H2::H1OverP1) -> ProjectionBetweenH1
	{}
	Proj := New(ProjectionBetweenH1);
	Proj`H1 := H1;
	Proj`H2 := H2;

	CanonicalProjection(Proj);
	CalculateBasis(~Proj`H1);
	CalculateBasis(~Proj`H2);
	BasisOfKernel(~Proj);

	return Proj;
end intrinsic;

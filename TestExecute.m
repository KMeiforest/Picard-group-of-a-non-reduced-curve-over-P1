// The code I will use for the stuff in the thesis... (I hope..)

// time TestCurve(k,a,b,3348,2);

// Bsp. eine Kurve, verschiedene Potenzen
SetAssertions(0);
k := GF(17);
// SetSeed(3347); a := Random(k); b := Random(k);
a := k!9; b := k!13;  // Z/19 * Z
output := "";
output *:= TestCurve(k,a,b,3348,2);
// output;
output *:= TestCurve(k,a,b,3348,3);
// output;
output *:= TestCurve(k,a,b,3348,4);
// output;


SetAssertions(0);
// Bsp. eine Gleichung, verschiedene Körper
a := 4; b := 3; n := 2;
k := GF(5);
output *:= TestCurve(k,k!a,k!b,3348,n);
k := GF(7);
output *:= TestCurve(k,k!a,k!b,3348,n);
k := GF(17);
output *:= TestCurve(k,k!a,k!b,3348,n);
k := GF(17^2);
output *:= TestCurve(k,k!a,k!b,3348,n);
k := GF(97);
output *:= TestCurve(k,k!a,k!b,3348,n);
k := GF(1009);
output *:= TestCurve(k,k!a,k!b,3348,n);
output;

SetAssertions(0);
// Bsp. eine Gleichung, verschiedene Körper
a := 4; b := 3; n := 3;
k := GF(5);
output *:= TestCurve(k,k!a,k!b,3348,n);
k := GF(7);
output *:= TestCurve(k,k!a,k!b,3348,n);
k := GF(17);
output *:= TestCurve(k,k!a,k!b,3348,n);
k := GF(17^2);
output *:= TestCurve(k,k!a,k!b,3348,n);
k := GF(97);
output *:= TestCurve(k,k!a,k!b,3348,n);
k := GF(1009);
output *:= TestCurve(k,k!a,k!b,3348,n);
// output;


// supersingular elliptic curve
SetAssertions(0);
k := GF(5);
a := k!0; b := k!1;
output *:= TestCurve(k,a,b,1234234,2);

k := GF(17);
a := k!0; b := k!1;
output *:= TestCurve(k,a,b,1234234,2);

k := GF(7);
a := k!1; b := k!0;
output *:= TestCurve(k,a,b,1234234,2);

/*
pp := 3347;
k := GF(pp);
SetSeed(3347); a := Random(k); b := Random(k); // Z/2 + Z/1684 + Z
output *:= TestCurve(k,a,b,123123411,2);
output *:= TestCurve(k,a,b,123123411,3);
output;
*/

// Q, restart before running this! (Q is delicate with the seeds)
// For whatever reason, this still does not run always the same
SetAssertions(0);
k := Rationals();
a := -24381675; b := -46008884250; // (Z * ) Z / 2Z
TestCurve(k,k!a,k!b,1231231,2);
TestCurve(k,k!a,k!b,123123347,3 : NumTests := 1);

/*
SetProfile(true);
time TestCurve(k,a,b,3348,2);
SetProfile(false);                             
G := ProfileGraph();
ProfilePrintByTotalTime(G);
*/
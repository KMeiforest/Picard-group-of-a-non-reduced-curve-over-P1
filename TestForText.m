// returns: k,a,b,Pic(Xred), Max Degrees in Basis of Kernel, time H1Isomor berechnen, time (3x coordinaten berechnen) / 3, memory
intrinsic TestCurve(k::Fld, a::FldElt, b::FldElt, Seed::RngIntElt, n::RngIntElt : MuEqm1 := false, NumTests := 3)  -> MonStgElt
    {}
    ResetMaximumMemoryUsage();
    ret := "";
    if IsFinite(k) then
        ret *:= "$\\F_{" * IntegerToString(#k) * "}$";
    else
        ret *:= "$\\Q$";
    end if;
    ret *:= " & ";
    ret *:= "$ "*Sprint(a)*" $" * " & " * "$ "*Sprint(b)*" $" * " & $" * Sprint(n) * " $ &";

    T := Realtime();
    H1I := CreateH1Isomorphism(k, k!a, k!b, n : NewMethod := true);
    TimeCreate := Realtime() - T;
    if IsFinite(k) then
        ret *:= "$ "*AbelianDecompositionString(H1I`EC`G)*" $" * " & ";
    else
        ret *:= "$"*AbelianDecompositionString(H1I`EC`G) * " \\times \\Z$" * " & ";
        // for Q, we also need the degree part, which is not in G (it is for finite fields)
        // in my implementation, it is at the beginning, but for printing, we but it at the end
        // since the other free parts are there
    end if;
    // H1I`EC`G;
    // ret *:= "$ "*IntegerToString(Maximum([ MaxDegree(b) : b in H1I`BasisKernel ])) * " $ & ";
    ret *:= "$ "*Sprint(Round(TimeCreate)) * "$ & ";
	// return Maximum([ MaxDegree(b) : b in H1I`CNX`BasisH1NX[1] ]);

    // Maximum([ MaxDegree(b) : b in H1I`BasisKernel ]);

    "Basis calculated";

    SetSeed(Seed);
    T := Realtime();
    for _ in [1..NumTests] do
        if IsFinite(k) then
            lambda_gen := [Random(k) : _ in [1..#H1I`BasisKernel]];
        else
            lambda_gen := [ Random([-10..10]) / Random([-10..-1] cat [1..10]) : _ in [1..#H1I`BasisKernel]];
        end if;
        if MuEqm1 then
            mu_gen := [-1 : _ in [1..#H1I`LiftedGeneratorsPicRed]];
        else
            if IsFinite(k) then
                mu_gen := [Random([-10..10]) : _ in [1..#H1I`LiftedGeneratorsPicRed]];
            else
                mu_gen := [Random([-3..3]) : _ in [1..#H1I`LiftedGeneratorsPicRed]];
            end if;
        end if;

        a := MapToC1(H1I, lambda_gen, mu_gen);
        if IsFinite(k) then
            bb := RandomC0Element(a`Parent);
            a := a*CDerivative(bb);
        end if;
        // SetAssertions(1); // Otherwise, this takes ages...
        lambda, mu := CoordinatesH1(H1I, a);
        DifferenceInKernelEpimorphism(H1I, lambda, mu, lambda_gen, mu_gen);
    end for;
    if NumTests ne 0 then
        TimeCalculateCoordinates := (Realtime() - T) / NumTests;
        ret *:= "$ "*Sprint(Round(TimeCalculateCoordinates)) * " $ \\\\ \n ";
        // ret *:= "$"*Sprint(TimeCalculateCoordinates) * "$ & ";
        // ret *:= "$"*Sprint(GetMaximumMemoryUsage()) * "$ \\\\";
    end if;
    
    // Sprint(#H1I`BasisKernel);
    return ret;
end intrinsic;

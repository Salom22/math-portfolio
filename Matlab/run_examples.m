% Run from the Matlab directory.
assert(abs(simpson(@(x) x.^2,0,1,2)-1/3) < 1e-14)
assert(abs(simpson(@(x) x.^3,0,1,2)-1/4) < 1e-14)
assert(abs(simpson(@(x) x.^2,1,0,8)+1/3) < 1e-14)
caught = false;
try
    simpson(@sin,0,1,3);
catch e
    caught = strcmp(e.identifier,'simpson:odd');
end
assert(caught)
fprintf(' n     Simpson error       RK4 error\n');
previous = [Inf Inf];
for n = [4 8 16 32 64]
    s = simpson(@sin,0,pi,n);
    [t,y] = rk4(@(t,u) u,0,1,1,n);
    errors = [abs(s-2),abs(y(end)-exp(1))];
    fprintf('%2d     %.9e     %.9e\n',n,errors(1),errors(2));
    assert(all(errors < previous))
    previous = errors;
end
assert(all(errors < 1e-7))
[x,y] = meshgrid(linspace(-1,1,128));
A = 180*(x.^2+y.^2 < 0.4) + 35*(x+1);
fprintf('Target    Actual     RMSE\n');
last = Inf;
for p = [0.01 0.05 0.15 1]
    [B,kept,r] = spectral(A,p);
    fprintf('%5.1f%%    %6.2f%%    %.6f\n',100*p,100*kept,r);
    assert(kept >= p && r <= last+1e-10)
    last = r;
end
assert(max(abs(A(:)-B(:))) < 1e-10)
disp('All checks passed.')

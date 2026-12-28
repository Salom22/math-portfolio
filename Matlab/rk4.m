function [t,y] = rk4(f,a,b,y0,n)
% Fixed-step Runge-Kutta for a scalar initial value problem.
validateattributes(n,{'numeric'},{'scalar','integer','positive','finite'});
validateattributes(y0,{'numeric'},{'scalar','finite'});
h = (b-a)/n;
t = linspace(a,b,n+1);
y = zeros(1,n+1);
y(1) = y0;
for j = 1:n
    x = t(j);
    u = y(j);
    k1 = f(x,u);
    k2 = f(x+h/2,u+h*k1/2);
    k3 = f(x+h/2,u+h*k2/2);
    k4 = f(x+h,u+h*k3);
    y(j+1) = u + h*(k1 + 2*k2 + 2*k3 + k4)/6;
end
end

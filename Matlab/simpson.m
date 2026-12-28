function value = simpson(f,a,b,n)
% Composite Simpson rule. f must accept a row vector.
validateattributes(n,{'numeric'},{'scalar','integer','positive','finite'});
if mod(n,2) ~= 0
    error('simpson:odd','Use an even number of subintervals.');
end
x = linspace(a,b,n+1);
y = f(x);
if ~isequal(size(x),size(y)) || any(~isfinite(y))
    error('simpson:input','Expected one finite value per node.');
end
h = (b-a)/n;
odd = sum(y(2:2:n));
even = sum(y(3:2:n-1));
value = (h/3)*(y(1) + 4*odd + 2*even + y(end));
end

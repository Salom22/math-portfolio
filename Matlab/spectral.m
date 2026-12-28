function [B,kept,rmse] = spectral(A,p)
% Adapted from the group FFT study by J. Salom, T. Juan and B. Barcelo.
% Retain all coefficients tied at the threshold, including conjugate pairs.
validateattributes(A,{'numeric'},{'real','2d','finite','nonempty'});
validateattributes(p,{'numeric'},{'real','scalar','>',0,'<=',1});
A = double(A);
F = fft(fft(A,[],2),[],1);
magnitudes = sort(abs(F(:)),'descend');
cut = magnitudes(ceil(p*numel(F)));
mask = abs(F) >= cut;
[m,n] = size(A);
mask = mask | mask([1 m:-1:2],[1 n:-1:2]);
B = real(ifft2(F.*mask));
kept = nnz(mask)/numel(mask);
rmse = sqrt(mean((A(:)-B(:)).^2));
end

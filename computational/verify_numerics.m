% VERIFY_NUMERICS  Double-precision checks for the Lean library CertifiedEigenvalues.
%
%   GNU Octave:  octave --no-gui computational/verify_numerics.m
%   MATLAB:      matlab -batch "run('computational/verify_numerics.m')"
%
% Reads computational/certificate.json, the certificate that Lean checks exactly, and repeats the
% checks of verify_numerics.py that make sense in floating point. Exits with an error if a check
% fails. No toolboxes are used. All arithmetic here is IEEE double precision, so these are
% consistency checks; the proof is in Lean.

here = fileparts(mfilename('fullpath'));
cert = jsondecode(fileread(fullfile(here, 'certificate.json')));

A = cert.matrix;
n = size(A, 1);
V = cert.vec.';                                   % columns are the approximate eigenvectors
radius = cert.radius(:, 1) ./ cert.radius(:, 2);
gap    = cert.gap(:, 1)    ./ cert.gap(:, 2);
lower  = cert.lower(:, 1)  ./ cert.lower(:, 2);
upper  = cert.upper(:, 1)  ./ cert.upper(:, 2);

names = {};
passed = [];
details = {};

% 1. Relative residuals are bounded by the certified radii.
rho = zeros(n, 1);
relres = zeros(n, 1);
for i = 1:n
    v = V(:, i);
    rho(i) = (v' * A * v) / (v' * v);
    relres(i) = norm(A * v - rho(i) * v) / norm(v);
end
names{end+1} = 'residual_le';
passed(end+1) = isequal(A, A') && all(relres <= radius);
details{end+1} = sprintf('largest relative residual %.2e', max(relres));

% 2. Residual intervals are separated by the certified gaps.
separated = all(radius < gap);
for i = 1:n
    for j = [1:i-1, i+1:n]
        separated = separated && (gap(i) + radius(j) <= abs(rho(i) - rho(j)));
    end
end
names{end+1} = 'gap_le';
passed(end+1) = separated;
details{end+1} = sprintf('smallest gap %.1f', min(gap));

% 3. The Kato-Temple intervals agree with the claimed enclosures. The margins are of the order of
%    the output rounding 1e-11, so a rounding allowance of a few ulps is needed.
allowance = 8 * eps(max(abs(upper)));
err = radius.^2 ./ gap;
names{end+1} = 'kato_temple_intervals';
passed(end+1) = all(lower <= rho - err + allowance) && all(rho + err <= upper + allowance);
details{end+1} = sprintf('largest certified error %.2e', max(err));

% 4. Eigenvalues computed by the built-in solver lie in the enclosures.
w = sort(eig(A));
names{end+1} = 'eig_in_enclosure';
passed(end+1) = all(lower - allowance <= w) && all(w <= upper + allowance);
details{end+1} = sprintf('widest enclosure %.1e', max(upper - lower));

% 5. Kato-Temple and eigenvector bounds on deterministic symmetric test matrices.
ok = true;
used = 0;
tol = 1e-10;
for k = 1:200
    m = 2 + mod(k, 7);
    B = sin(k * (1:m)' * (1:m) + (1:m)');
    B = (B + B') / 2;
    [Q, D] = eig(B);
    d = diag(D);
    p = 1 + mod(k, m);
    x = Q(:, p) + 10^(-mod(k, 5)) * cos(k + (1:m)');
    x = x / norm(x);
    r0 = x' * B * x;
    res = norm(B * x - r0 * x);
    [dist, order] = sort(abs(d - r0));
    ok = ok && dist(1) <= res + tol;
    if dist(1) < dist(2)
        used = used + 1;
        q = Q(:, order(1));
        ok = ok && dist(1) * dist(2) <= res^2 + tol;
        ok = ok && norm(x - q * (q' * x)) * dist(2) <= res + tol;
    end
end
names{end+1} = 'kato_temple_test_matrices';
passed(end+1) = ok;
details{end+1} = sprintf('%d matrices', used);

% 6. The Rayleigh quotient error is quadratic in the eigenvector error.
[Q, D] = eig(A);
[d, order] = sort(diag(D));
Q = Q(:, order);
h = 2 .^ -(3:10);
e = zeros(size(h));
for k = 1:numel(h)
    x = Q(:, 1) + h(k) * Q(:, 2);
    e(k) = (x' * A * x) / (x' * x) - d(1);
end
slope = polyfit(log(h), log(e), 1);
names{end+1} = 'quadratic_convergence';
passed(end+1) = abs(slope(1) - 2) < 0.02;
details{end+1} = sprintf('observed order %.3f', slope(1));

for k = 1:numel(names)
    if passed(k)
        status = 'PASS';
    else
        status = 'FAIL';
    end
    fprintf('[%s] %s: %s\n', status, names{k}, details{k});
end
fprintf('%d passed, %d failed\n', sum(passed == 1), sum(passed == 0));
if any(passed == 0)
    error('verify_numerics:failed', 'numerical verification failed');
end

/* Error of the scheme at a fixed time, for C2 profiles, against the bound (2R/L)(1 + L^2/(D t)) h^2.
   L = D = 1, tau = h^2/2, the largest stable timestep. Long double arithmetic, so this measures the
   method, not rounding. The exact solution is a cosine series with numerical coefficients.
   Build: gcc -O3 measure_fixed_time.c -o measure_fixed_time -lm */
#include <stdio.h>
#include <math.h>
#include <stdlib.h>
typedef long double R;
static R PI;
static R f(int kind, R x) {
  if (kind == 0) return x;
  if (kind == 1) return x * x;
  return powl(fabsl(x - 0.3L), 2.5L);              /* C2, but not C3 */
}
static R rough(int kind) {                         /* |f'(0)| + |f'(1)| + max |f''| */
  if (kind == 0) return 2;
  if (kind == 1) return 4;
  return 2.5L * powl(0.3L, 1.5L) + 2.5L * powl(0.7L, 1.5L) + 3.75L * sqrtl(0.7L);
}
int main(void) {
  PI = acosl(-1);
  const char *name[3] = {"x", "x^2", "|x-0.3|^2.5"};
  const R times[3] = {0.01L, 0.1L, 1};
  enum { M = 80, Q = 1 << 17 };
  printf("%-12s %5s %5s %11s %8s %10s %11s\n", "profile", "time", "cells", "error", "falls by", "error/h^2", "bound/h^2");
  for (int kind = 0; kind < 3; kind++) {
    R c[M];
    for (int m = 0; m < M; m++) {
      c[m] = 0;
      for (int j = 0; j < Q; j++) c[m] += f(kind, (j + 0.5L) / Q) * cosl(m * PI * (j + 0.5L) / Q);
      c[m] *= (m ? 2.0L : 1.0L) / Q;
    }
    for (int it = 0; it < 3; it++) {
      R last = 0;
      for (int n = 25; n <= 400; n *= 2) {
        R h = 1.0L / n, r = 0.5L, t = 0;
        long K = (long)ceill(times[it] / (r * h * h));
        r = times[it] / K / (h * h);
        R *u = malloc(n * sizeof(R)), *a = malloc(n * sizeof(R)), *b = malloc(n * sizeof(R));
        for (int i = 0; i < n; i++) u[i] = f(kind, (i + 0.5L) * h);
        for (long s = 0; s < K; s++) {
#define STAGE(p, q) for (int i = 0; i < n; i++) \
          q[i] = p[i] + r * (p[i < n - 1 ? i + 1 : i] - 2 * p[i] + p[i ? i - 1 : 0]);
          STAGE(u, a) STAGE(a, b)
          for (int i = 0; i < n; i++) u[i] = (u[i] + b[i]) / 2;
        }
        t = times[it];
        R e = 0;
        for (int i = 0; i < n; i++) {
          R v = 0;
          for (int m = 0; m < M; m++) v += c[m] * expl(-m * m * PI * PI * t) * cosl(m * PI * (i + 0.5L) * h);
          if (fabsl(v - u[i]) > e) e = fabsl(v - u[i]);
        }
        printf("%-12s %5.2Lf %5d %11.3Le ", name[kind], t, n, e);
        if (last > 0) printf("%8.2Lf", last / e); else printf("%8s", "");
        printf(" %10.4Lf %11.1Lf\n", e / (h * h), 2 * rough(kind) * (1 + 1 / t));
        last = e;
        free(u); free(a); free(b);
      }
    }
  }
  return 0;
}

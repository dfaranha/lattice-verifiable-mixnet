/**
 * @file
 *
 * The flooding noise of the improved scheme (include/improved/scheme.hpp,
 * "Decryption and tally" of the design note): trustee j's term for a
 * ciphertext c is
 *
 *   E'_{j,c} <- D_{sigma_f}^N, drawn again while ||E'_{j,c}||_2 > B_E,
 *
 * with all its coins from PRF(kappa_j, eid || c). The PRF is SHAKE128 of
 *
 *   "improved/flood/1" || kappa_j (32 B) || eid (16 B) || u || v,
 *
 * c in its canonical bytes (put_vec, put_poly: fixed lengths, so the input
 * parses uniquely), squeezed for as long as the sampler needs. LaZer has
 * SHAKE128 but not SHAKE256; with a 256-bit key SHAKE128 is a PRF at the
 * 128-bit level the rest of the scheme targets. The same (kappa_j, eid, c)
 * gives the same E', so asking a trustee to decrypt c again teaches nothing
 * new. The rejections continue the same stream, so they are deterministic too.
 *
 * The sampler is COSAC [Sun, Zhou, Ji, Zhang, Tao, ePrint 2021/199], the
 * double-precision version of src/sample_z_small.c (centre 0), with its bytes
 * from the PRF stream instead of the global AES stream: Box-Muller from 53-bit
 * uniforms, rounding, and an acceptance test exp(-((y^2 - x^2) / 2 sigma^2))
 * against 104 random bits. sigma_f = 1.8e8 is well inside its range (it
 * supports up to 1.8e15).
 */

#include <cmath>
#include <cstring>

#include "improved/scheme.hpp"

namespace imp {

namespace {

/* The PRF stream, read through a buffer. */
struct prf_stream {
	void *st;
	uint8_t buf[4096];
	size_t pos;

	prf_stream(size_t n, const uint8_t *const in[], const size_t len[]) {
		st = imp_shake128_open(n, in, len);
		pos = sizeof(buf);
	}
	~prf_stream() {
		imp_shake128_close(st);
	}
	void read(uint8_t *out, size_t n) {
		while (n > 0) {
			if (pos == sizeof(buf)) {
				imp_shake128_read(st, buf, sizeof(buf));
				pos = 0;
			}
			size_t k = std::min(n, sizeof(buf) - pos);
			memcpy(out, buf + pos, k);
			out += k;
			pos += k;
			n -= k;
		}
	}
};

}                               /* namespace */

/* COSAC's constants, as in src/sample_z_small.c. */
#define FP_PRECISION 	53
#define FP_FACTOR 		(1.0 / (1LL << FP_PRECISION))
#define FP_MASK 		((1LL << FP_PRECISION) - 1)
#define BOX_MULLER_BYTES (8 * 2)
#define COMP_ENTRY_SIZE 13
#define COSAC_EXP_MANTISSA_PRECISION 52
#define COSAC_EXP_MANTISSA_MASK ((1LL << COSAC_EXP_MANTISSA_PRECISION) - 1)
#define COSAC_R_MANTISSA_PRECISION (COSAC_EXP_MANTISSA_PRECISION + 1)
#define COSAC_R_MANTISSA_MASK ((1LL << COSAC_R_MANTISSA_PRECISION) - 1)
#define COSAC_R_EXPONENT_L (8 * COMP_ENTRY_SIZE - COSAC_R_MANTISSA_PRECISION)
#define COSAC_DOUBLE_ONE (0x3ffLL << 52)
#define DISCRETE_BYTES 	(2 * COMP_ENTRY_SIZE)

static const double pi2 = 2 * M_PI;
static const double sqrt_pi2 = 2 / (M_SQRT1_2 * M_2_SQRTPI);

static inline uint64_t load_40(const uint8_t *x) {
	return (uint64_t) x[0] | (uint64_t) x[1] << 8 | (uint64_t) x[2] << 16
			| (uint64_t) x[3] << 24 | (uint64_t) x[4] << 32;
}

/* 1 with probability x, for x in [2^-52, 1], from the 13 bytes at r. */
static inline int cosac_comp(const uint8_t *r, const double x) {
	uint64_t res, res_mantissa, res_exponent, r1, r2, r_mantissa, r_exponent;

	memcpy(&res, &x, sizeof(res));
	res_mantissa = (res & COSAC_EXP_MANTISSA_MASK) | (1LL << COSAC_EXP_MANTISSA_PRECISION);
	res_exponent = COSAC_R_EXPONENT_L - 0x3ff + 1 + (res >> COSAC_EXP_MANTISSA_PRECISION);
	memcpy(&r1, r, sizeof(r1));
	r2 = load_40(r + 8);
	r_mantissa = r1 & COSAC_R_MANTISSA_MASK;
	r_exponent = (r1 >> COSAC_R_MANTISSA_PRECISION) | (r2 << (64 - COSAC_R_MANTISSA_PRECISION));
	return (res == (uint64_t) COSAC_DOUBLE_ONE)
			|| ((r_mantissa < res_mantissa) && (r_exponent < (1ULL << res_exponent)));
}

/* One sample of D_sigma (centre 0), from the stream. */
static int64_t cosac(prf_stream & s, double sigma) {
	uint8_t r[DISCRETE_BYTES], r_bm[BOX_MULLER_BYTES];
	double sigma2 = -sigma * sigma * 2, norm[2] = { 0, 0 };
	int head = 2;

	/* the centre itself, with probability rho(0) / rho(Z) */
	s.read(r, COMP_ENTRY_SIZE);
	if (cosac_comp(r, 1.0 / (sigma * sqrt_pi2))) {
		return 0;
	}
	for (;;) {
		s.read(r, DISCRETE_BYTES);
		for (int i = 0; i < 2; i++, head++) {
			if (head >= 2) {
				uint64_t u1, u2;
				double r1, r2;

				head = 0;
				s.read(r_bm, BOX_MULLER_BYTES);
				memcpy(&u1, r_bm, sizeof(u1));
				memcpy(&u2, r_bm + 8, sizeof(u2));
				r1 = ((u1 & FP_MASK) + 1) * FP_FACTOR;
				r2 = ((u2 & FP_MASK) + 1) * FP_FACTOR;
				r1 = sqrt(-2 * log(r1)) * sigma;
				r2 = r2 * pi2;
				norm[0] = r1 * sin(r2);
				norm[1] = r1 * cos(r2);
			}
			double yr = floor(norm[head]) + (norm[head] >= 0);
			double rej = exp((yr + norm[head]) * (yr - norm[head]) / sigma2);
			if (cosac_comp(r + i * COMP_ENTRY_SIZE, rej)) {
				return (int64_t) yr;
			}
		}
	}
}

i128 l2sq128(const int64_t *x, size_t n) {
	i128 s = 0;
	for (size_t i = 0; i < n; i++) {
		s += (i128) x[i] * x[i];
	}
	return s;
}

int flood_noise(int64_t E[N], const uint8_t kappa[32], const uint8_t eid[16],
		const ct_t & c) {
	static const uint8_t label[] = "improved/flood/1";
	std::vector < uint8_t > bytes;
	int restarts = 0;

	put_vec(bytes, c.u);
	put_poly(bytes, c.v);
	const uint8_t *in[] = { label, kappa, eid, bytes.data() };
	const size_t len[] = { sizeof(label) - 1, 32, 16, bytes.size() };
	prf_stream s(4, in, len);
	for (;;) {
		for (int i = 0; i < N; i++) {
			E[i] = cosac(s, SIGMA_F);
		}
		if (l2sq128(E, N) <= FLOOD_L2SQ) {
			return restarts;
		}
		restarts++;
	}
}

}                               /* namespace imp */

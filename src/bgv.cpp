#include "test.h"
#include "bench.h"
#include "common.h"
#include <sys/random.h>
#include <cstdlib>
#include "sample_z_small.h"
#include "blake3.h"

void ghl_sample_message(params::poly_q & m) {
	// Sample a short polynomial.
	std::array < mpz_t, DEGREE > coeffs;
	uint64_t buf;

	size_t bits_in_moduli_product = params::poly_p::bits_in_moduli_product();
	for (size_t i = 0; i < params::poly_p::degree; i++) {
		mpz_init2(coeffs[i], bits_in_moduli_product << 2);
	}

	for (size_t j = 0; j < params::poly_p::degree / 2; j += 32) {
		if (getrandom(&buf, sizeof(buf), 0) != sizeof(buf)) {
			fprintf(stderr, "ERROR: could not read entropy for message\n");
			abort();
		}
		for (size_t k = 0; k < 64; k += 2) {
			mpz_set_ui(coeffs[j + k / 2], (buf >> k) % PRIMEP);
		}
	}
	m.mpz2poly(coeffs);

	for (size_t i = 0; i < params::poly_p::degree; i++) {
		mpz_clear(coeffs[i]);
	}
}

void bgv_sample_message(params::poly_p & m) {
	// Sample a short polynomial.
	std::array < mpz_t, DEGREE > coeffs;
	uint64_t buf;

	size_t bits_in_moduli_product = params::poly_p::bits_in_moduli_product();
	for (size_t i = 0; i < params::poly_p::degree; i++) {
		mpz_init2(coeffs[i], bits_in_moduli_product << 2);
	}

	for (size_t j = 0; j < params::poly_p::degree; j += 32) {
		if (getrandom(&buf, sizeof(buf), 0) != sizeof(buf)) {
			fprintf(stderr, "ERROR: could not read entropy for message\n");
			abort();
		}
		for (size_t k = 0; k < 64; k += 2) {
			mpz_set_ui(coeffs[j + k / 2], (buf >> k) % PRIMEP);
		}
	}
	m.mpz2poly(coeffs);

	for (size_t i = 0; i < params::poly_p::degree; i++) {
		mpz_clear(coeffs[i]);
	}
}

void bgv_rdc(params::poly_p & m) {
	// Sample a short polynomial.
	std::array < mpz_t, DEGREE > coeffs;

	size_t bits_in_moduli_product = params::poly_p::bits_in_moduli_product();
	for (size_t i = 0; i < params::poly_p::degree; i++) {
		mpz_init2(coeffs[i], bits_in_moduli_product << 2);
	}

	m.poly2mpz(coeffs);
	for (size_t j = 0; j < params::poly_p::degree; j++) {
		mpz_mod_ui(coeffs[j], coeffs[j], PRIMEP);
	}
	m.mpz2poly(coeffs);

	for (size_t i = 0; i < params::poly_p::degree; i++) {
		mpz_clear(coeffs[i]);
	}
}

/* A polynomial with coefficients from D_sigma, centred at zero, in the
 * coefficient domain; the squared norm and largest coefficient are added to
 * the running totals for the caller's rejection test. */
static void bgv_sample_gauss(params::poly_q & r, double sigma, __int128 & l2,
		int64_t & linf) {
	__int128 v[DEGREE];

	for (size_t i = 0; i < DEGREE; i++) {
		int64_t z = sample_z(0.0, sigma);

		v[i] = z;
		l2 += (__int128) z * z;
		linf = max(linf, z < 0 ? -z : z);
	}
	util::set_signed(r, v);
}

/* Generate a key pair: (s, e) from D_{SIGMA_S}, drawn again past
 * ||(s, e)||_2^2 > KEY_L2SQ, which the hint analysis bounds the key by. */
void bgv_keygen(bgvkey_t & pk, params::poly_q & sk) {
	params::poly_q e;
	__int128 l2;
	int64_t linf;

	do {
		l2 = linf = 0;
		bgv_sample_gauss(sk, SIGMA_S, l2, linf);
		bgv_sample_gauss(e, SIGMA_S, l2, linf);
	} while (l2 > KEY_L2SQ);
	pk.a = nfl::uniform();

	sk.ntt_pow_phi();
	e.ntt_pow_phi();

	pk.b = pk.a * sk;
	for (size_t i = 0; i < PRIMEP; i++) {
		pk.b = pk.b + e;
	}
}

void bgv_keyshare(params::poly_q s[], size_t shares, params::poly_q & sk) {
	params::poly_q t = sk;
	for (size_t i = 1; i < shares; i++) {
		s[i] = nfl::uniform();
		s[i].ntt_pow_phi();
		t = t - s[i];
	}
	s[0] = t;
}

/* As bgv_encrypt, and also return the randomness r, e1 and e2, in the
 * coefficient domain, for the voter's ballot proof. */
void bgv_encrypt_rand(bgvenc_t & c, bgvkey_t & pk, params::poly_p & m,
		params::poly_q & r_out, params::poly_q & e1_out, params::poly_q & e2_out) {
	std::array < mpz_t, DEGREE > coeffs;
	params::poly_q e1, e2, r;
	__int128 l2;
	int64_t linf;

	/* (r, e1, e2) from D_{SIGMA_R}, drawn again past the l2 bound the ballot
	 * proof shows or the l_inf bound the proof of re-encryption shows. */
	do {
		l2 = linf = 0;
		bgv_sample_gauss(r, SIGMA_R, l2, linf);
		bgv_sample_gauss(e1, SIGMA_R, l2, linf);
		bgv_sample_gauss(e2, SIGMA_R, l2, linf);
	} while (l2 > RAND_L2SQ || linf > RAND_INF);

	r_out = r;
	e1_out = e1;
	e2_out = e2;
	e1.ntt_pow_phi();
	e2.ntt_pow_phi();
	r.ntt_pow_phi();

	c.u = pk.a * r;
	c.v = pk.b * r;
	for (size_t i = 0; i < PRIMEP; i++) {
		c.u = c.u + e1;
		c.v = c.v + e2;
	}

	for (size_t i = 0; i < params::poly_q::degree; i++) {
		mpz_init2(coeffs[i], params::poly_q::bits_in_moduli_product() << 2);
	}

	m.poly2mpz(coeffs);
	r.mpz2poly(coeffs);
	r.ntt_pow_phi();
	c.v = c.v + r;

	for (size_t i = 0; i < params::poly_q::degree; i++) {
		mpz_clear(coeffs[i]);
	}
}

void bgv_encrypt(bgvenc_t & c, bgvkey_t & pk, params::poly_p & m) {
	params::poly_q r, e1, e2;

	bgv_encrypt_rand(c, pk, m, r, e1, e2);
}

void bgv_add(bgvenc_t & c, bgvenc_t & d, bgvenc_t & e) {
	c.u = d.u + e.u;
	c.v = d.v + e.v;
}

void bgv_decrypt(params::poly_p & m, bgvenc_t & c, params::poly_q & sk) {
	std::array < mpz_t, DEGREE > coeffs;
	params::poly_q t = c.v - sk * c.u;
	mpz_t qDivBy2;

	mpz_init(qDivBy2);
	for (size_t i = 0; i < params::poly_q::degree; i++) {
		mpz_init2(coeffs[i], params::poly_q::bits_in_moduli_product() << 2);
	}
	mpz_fdiv_q_2exp(qDivBy2, params::poly_q::moduli_product(), 1);

	// Reduce the coefficients
	t.invntt_pow_invphi();
	t.poly2mpz(coeffs);
	for (size_t i = 0; i < params::poly_q::degree; i++) {
		util::center(coeffs[i], coeffs[i], params::poly_q::moduli_product(),
				qDivBy2);
		mpz_mod_ui(coeffs[i], coeffs[i], PRIMEP);
	}
	m.mpz2poly(coeffs);

	mpz_clear(qDivBy2);
	for (size_t i = 0; i < params::poly_q::degree; i++) {
		mpz_clear(coeffs[i]);
	}
}

/* As bgv_distdec, and also return the flooding noise E_j, in the coefficient
 * domain, which the trustee's proof of correct decryption commits to:
 * t_j = s_j u + p E_j, E_j from D_{SIGMA_F}, drawn again past a coefficient of
 * B_E. E_j is a PRF of the ciphertext under the trustee's share: the stream it
 * is drawn from is keyed with a hash of s_j, u and v. Asked to decrypt the same
 * ciphertext twice, a trustee then publishes the same share, not a second hint
 * on its key and on the ciphertext's randomness; the hint count
 * scripts/flooding_params.py sizes SIGMA_F for is one per trustee and ballot. */
void bgv_distdec_noise(params::poly_q & tj, params::poly_q & Ej_out,
		bgvenc_t & c, params::poly_q & sj) {
	static const char label[] = "lvm flooding noise, v1";
	const size_t bytes = sizeof(*sj.data()) * DEGREE;
	uint8_t seed[BLAKE3_OUT_LEN];
	blake3_hasher hasher;
	params::poly_q Ej;
	__int128 l2;
	int64_t linf;

	blake3_hasher_init(&hasher);
	blake3_hasher_update(&hasher, (const uint8_t *)label, sizeof(label) - 1);
	blake3_hasher_update(&hasher, (const uint8_t *)sj.data(), bytes);
	blake3_hasher_update(&hasher, (const uint8_t *)c.u.data(), bytes);
	blake3_hasher_update(&hasher, (const uint8_t *)c.v.data(), bytes);
	blake3_hasher_finalize(&hasher, seed, BLAKE3_OUT_LEN);

	/* Neither the bytes the sampler holds from the stream before, nor the
	 * PRF's after, may mix with the other. */
	sample_z_flush();
	nfl::fastrandombytes_seed_secret(seed);
	do {
		l2 = linf = 0;
		bgv_sample_gauss(Ej, SIGMA_F, l2, linf);
	} while (linf > B_E);
	sample_z_flush();
	nfl::fastrandombytes_reseed();
	memset(seed, 0, sizeof(seed));

	Ej_out = Ej;
	Ej.ntt_pow_phi();
	tj = sj * c.u;
	for (size_t i = 0; i < PRIMEP; i++) {
		tj = tj + Ej;
	}
}

void bgv_distdec(params::poly_q & tj, bgvenc_t & c, params::poly_q & sj) {
	params::poly_q Ej;

	bgv_distdec_noise(tj, Ej, c, sj);
}

void bgv_comb(params::poly_p & m, bgvenc_t & c, params::poly_q t[],
		size_t shares) {
	std::array < mpz_t, DEGREE > coeffs;
	params::poly_q v;
	mpz_t qDivBy2;

	mpz_init(qDivBy2);
	for (size_t i = 0; i < params::poly_q::degree; i++) {
		mpz_init2(coeffs[i], params::poly_q::bits_in_moduli_product() << 2);
	}
	mpz_fdiv_q_2exp(qDivBy2, params::poly_q::moduli_product(), 1);

	v = c.v - t[0];
	for (size_t i = 1; i < shares; i++) {
		v = v - t[i];
	}
	v.invntt_pow_invphi();
	// Reduce the coefficients modulo p
	v.poly2mpz(coeffs);
	for (size_t i = 0; i < params::poly_q::degree; i++) {
		util::center(coeffs[i], coeffs[i], params::poly_q::moduli_product(),
				qDivBy2);
		mpz_mod_ui(coeffs[i], coeffs[i], PRIMEP);
	}
	m.mpz2poly(coeffs);

	mpz_clear(qDivBy2);
	for (size_t i = 0; i < params::poly_q::degree; i++) {
		mpz_clear(coeffs[i]);
	}
}

#ifdef MAIN
static void test() {
	bgvkey_t pk;
	params::poly_q sk, s[PARTIES], t[PARTIES], acc, mq;
	params::poly_p m, _m;
	bgvenc_t c1, c2;

	bgv_keygen(pk, sk);
	bgv_sample_message(m);

	TEST_BEGIN("BGV encryption is consistent") {
		bgv_encrypt(c1, pk, m);
		bgv_decrypt(_m, c1, sk);
		TEST_ASSERT(util::equal(m, _m), end);
		bgv_sample_message(m);
		bgv_decrypt(_m, c1, sk);
		TEST_ASSERT(!util::equal(m, _m), end);
		bgv_encrypt(c1, pk, m);
		bgv_keygen(pk, sk);
		bgv_decrypt(_m, c1, sk);
		TEST_ASSERT(!util::equal(m, _m), end);
	} TEST_END;

	TEST_BEGIN("BGV encryption is additively homomorphic") {
		bgv_sample_message(m);
		bgv_sample_message(_m);
		bgv_encrypt(c1, pk, m);
		bgv_encrypt(c2, pk, _m);
		bgv_add(c1, c1, c2);
		m = m + _m;
		bgv_rdc(m);
		bgv_decrypt(_m, c1, sk);
		TEST_ASSERT(util::equal(m, _m), end);
	} TEST_END;

	TEST_BEGIN("BGV distributed decryption is consistent") {
		bgv_keygen(pk, sk);
		bgv_encrypt(c1, pk, m);
		bgv_keyshare(s, PARTIES, sk);
		acc = s[0];
		for (size_t j = 1; j < PARTIES; j++) {
			acc = acc + s[j];
		}
		TEST_ASSERT(util::equal(sk, acc), end);
		for (size_t j = 0; j < PARTIES; j++) {
			bgv_distdec(t[j], c1, s[j]);
		}
		bgv_comb(_m, c1, t, PARTIES);
		TEST_ASSERT(util::equal(m, _m), end);
	} TEST_END;

	TEST_BEGIN("BGV partial decryption is a function of share and ciphertext") {
		params::poly_q t2, E1, E2;
		int64_t linf = 0;

		bgv_distdec_noise(t[0], E1, c1, s[0]);
		bgv_distdec_noise(t2, E2, c1, s[0]);
		TEST_ASSERT(util::equal(t[0], t2) && util::equal(E1, E2), end);
		bgv_distdec_noise(t2, E2, c1, s[1]);
		TEST_ASSERT(!util::equal(E1, E2), end);
		bgv_encrypt(c2, pk, m);
		bgv_distdec_noise(t2, E2, c2, s[0]);
		TEST_ASSERT(!util::equal(E1, E2), end);
		/* And within its bound. */
		{
			__int128 cf[DEGREE];

			util::centred(cf, E1);
			for (size_t i = 0; i < DEGREE; i++) {
				linf = max(linf, (int64_t) (cf[i] < 0 ? -cf[i] : cf[i]));
			}
		}
		TEST_ASSERT(linf <= B_E && linf > B_E / 64, end);
	} TEST_END;

  end:
	return;
}

static void bench() {
	bgvkey_t pk;
	params::poly_q sk, s[PARTIES], t[PARTIES], acc;
	params::poly_p m, _m;
	bgvenc_t c;

	BENCH_SMALL("bgv_keygen", bgv_keygen(pk, sk));

	BENCH_BEGIN("bgv_sample_message") {
		BENCH_ADD(bgv_sample_message(m));
	} BENCH_END;

	BENCH_BEGIN("bgv_encrypt") {
		BENCH_ADD(bgv_encrypt(c, pk, m));
	} BENCH_END;

	BENCH_BEGIN("bgv_decrypt") {
		bgv_encrypt(c, pk, m);
		BENCH_ADD(bgv_decrypt(_m, c, sk));
	} BENCH_END;

	BENCH_BEGIN("bgv_add") {
		BENCH_ADD(bgv_add(c, c, c));
	} BENCH_END;

	bgv_keyshare(s, PARTIES, sk);
	BENCH_BEGIN("bgv_distdec") {
		bgv_encrypt(c, pk, m);
		BENCH_ADD(bgv_distdec(t[0], c, s[0]));
	} BENCH_END;

	for (size_t i = 1; i < PARTIES; i++) {
		bgv_distdec(t[i], c, s[i]);
	}

	BENCH_BEGIN("bgv_comb") {
		BENCH_ADD(bgv_comb(_m, c, t, PARTIES));
	} BENCH_END;
}

int main(void) {
	printf("\n** Tests for BGV encryption:\n\n");
	test();

	printf("\n** Benchmarks for BGV encryption:\n\n");
	bench();

	return test_failures() != 0;
}
#endif

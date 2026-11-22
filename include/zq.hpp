/**
 * @file
 *
 * Polynomials over Z_q[X]/(X^N + 1) for a single prime q, as a drop-in for the
 * part of NFLlib's poly that this code uses.
 *
 * NFLlib keeps a ring element as residues modulo word-sized primes, so the
 * modulus the mix-net needed was a product of two 44-bit primes, and R_q split
 * into components whose challenges and openings could disagree (see
 * SOUNDNESS.md). Here q is one prime,
 *
 *   q = 1428664771320348673 = 2^60.31,
 *
 * which scripts/flooding_params.py sizes from the slack of the trustees'
 * Pi_BND once their noise is Gaussian flooding rather than 2^40 drowning; it
 * replaced 2^88 - 25 2^16 + 1. q = 1 mod 2^17, so R_q has a negacyclic NTT for
 * every degree up to 2^16, and 5 is a non-residue. A coefficient is one value
 * below q in a uint64_t, 8 bytes, so a ring element is 32 KiB, and the hashes
 * absorb it as POLY_BYTES (include/common.h).
 *
 * q < 2^61, so a sum of two values does not wrap and the product of two is
 * below 2^122: multiplication reduces that with Barrett's mu = 2^122 / q, and
 * the NTT multiplies by its fixed twiddles with Shoup's precomputed quotients.
 * No division.
 *
 * As in NFLlib, every operation is coefficient-wise, so * is the ring product
 * only in the NTT domain, and the samplers fill the coefficient domain.
 */

#ifndef ZQ_HPP
#define ZQ_HPP

#include <cstddef>
#include <cstdint>
#include <cstring>
#include <array>
#include <vector>
#include <algorithm>
#include <numeric>
#include <limits>
#include <stdexcept>
#include <gmp.h>
#include <nfl.hpp>

namespace zq {

typedef unsigned __int128 u128;

/* The modulus, as a word and, for the code that compares and casts against it
 * in 128 bits, as a u128 of the same value. */
static constexpr uint64_t Q = 1428664771320348673ULL;
static constexpr u128 MODULUS = Q;
/* floor(log2(q)) and the bits a value takes. */
static constexpr int Q_LOG2 = 60;
static constexpr int Q_BITS = 61;
static_assert(((uint64_t) 1 << Q_LOG2) <= Q && Q < ((uint64_t) 1 << Q_BITS),
		"Q_LOG2 and Q_BITS are q's");
/* Barrett's constant: floor(2^122 / q), below 2^62. */
static constexpr uint64_t MU = (uint64_t) ((((u128) 1) << 122) / Q);

/* Branch-free: on random data a branch here is mispredicted half the time,
 * which costs more than the arithmetic. r < 2^63 unless it wrapped. */
static inline uint64_t csub(uint64_t r) {
	r -= Q;
	return r + (Q & -(r >> 63));
}

static inline uint64_t add(uint64_t a, uint64_t b) {
	return csub(a + b);
}

static inline uint64_t sub(uint64_t a, uint64_t b) {
	uint64_t r = a - b;
	return r + (Q & -(r >> 63));
}

static inline uint64_t neg(uint64_t a) {
	return sub(0, a);
}

/* x mod q for x < 2^122: Barrett with k = 61, which leaves x - floor(x / q) q
 * off by at most 2q. */
static inline uint64_t reduce(u128 x) {
	const uint64_t qh = (uint64_t) ((((u128) (uint64_t) (x >> 60)) * MU) >> 62);
	return csub(csub((uint64_t) x - qh * Q));
}

static inline uint64_t mul(uint64_t a, uint64_t b) {
	return reduce((u128) a * b);
}

/* w' = floor(w 2^64 / q), for multiplying by the fixed w with mul_shoup. */
static inline uint64_t shoup(uint64_t w) {
	return (uint64_t) (((u128) w << 64) / Q);
}

/* a w mod q, for a < 2^64 and w < q with w' = shoup(w). */
static inline uint64_t mul_shoup(uint64_t a, uint64_t w, uint64_t wp) {
	const uint64_t h = (uint64_t) (((u128) a * wp) >> 64);
	return csub(a * w - h * Q);
}

static inline uint64_t pow(uint64_t a, u128 e) {
	uint64_t r = 1;
	a %= Q;
	while (e) {
		if (e & 1) {
			r = mul(r, a);
		}
		a = mul(a, a);
		e >>= 1;
	}
	return r;
}

/* a^-1 mod q, for a != 0. */
static inline uint64_t inv(uint64_t a) {
	return pow(a, Q - 2);
}

/* q as an mpz, set once. */
static inline const mpz_t &modulus_mpz() {
	struct holder {
		mpz_t q;
		holder() {
			mpz_init_set_ui(q, Q);
		}
	};
	static holder h;
	return h.q;
}

/* The tables of the negacyclic NTT of degree N: psi a primitive 2N-th root,
 * its powers in bit-reversed order and those of its inverse, each with its
 * Shoup quotient. */
template <size_t D> struct ntt_tables {
	std::vector<uint64_t> fwd, fwdp, bwd, bwdp;
	uint64_t ninv, ninvp;

	static const ntt_tables &get() {
		static ntt_tables t;
		return t;
	}

  private:
	ntt_tables() : fwd(D), fwdp(D), bwd(D), bwdp(D) {
		static_assert((D & (D - 1)) == 0 && D >= 2 && (Q - 1) % (2 * D) == 0,
				"a power of two the NTT supports");
		/* A quadratic non-residue g gives psi = g^((q-1)/2N) of order 2N. */
		uint64_t g = 2;
		while (pow(g, (Q - 1) / 2) != Q - 1) {
			g++;
		}
		const uint64_t psi = pow(g, (Q - 1) / (2 * D)), psiinv = inv(psi);
		unsigned logn = 0;
		while (((size_t) 1 << logn) < D) {
			logn++;
		}
		for (size_t i = 0; i < D; i++) {
			size_t r = 0;
			for (unsigned b = 0; b < logn; b++) {
				r |= ((i >> b) & 1) << (logn - 1 - b);
			}
			fwd[i] = pow(psi, r);
			fwdp[i] = shoup(fwd[i]);
			bwd[i] = pow(psiinv, r);
			bwdp[i] = shoup(bwd[i]);
		}
		ninv = zq::inv((uint64_t) D);
		ninvp = shoup(ninv);
	}
};

/* nfl::uniform, nfl::ZO_dist and nfl::hwt_dist are the samplers' tags, as in
 * NFLlib, so that the code that names them is unchanged. */
template <size_t Degree> class poly {
  public:
	typedef uint64_t value_type;
	static constexpr size_t degree = Degree;
	static constexpr size_t nmoduli = 1;

	poly() {
		std::memset(_data, 0, sizeof(_data));
	}
	/* The constant v (coefficient 0), as NFLlib's poly(v). */
	poly(value_type v) {
		std::memset(_data, 0, sizeof(_data));
		_data[0] = v % Q;
	}
	/* Values are reduced, so a u128, as the code that computes in 128 bits
	 * passes, is taken mod q too. */
	poly(u128 v) : poly((value_type) (v % Q)) {}
	poly(int v) : poly(v < 0 ? neg((uint64_t) (-(int64_t) v) % Q) : (uint64_t) v) {}
	poly(nfl::uniform const &m) {
		set(m);
	}
	poly(nfl::ZO_dist const &m) {
		set(m);
	}
	poly(nfl::hwt_dist const &m) {
		set(m);
	}

	/* Without these, x = 0 would be ambiguous: the samplers' tags are
	 * implicitly constructible from integers too. */
	poly &operator=(int v) {
		return *this = poly(v);
	}
	poly &operator=(value_type v) {
		return *this = poly(v);
	}
	poly &operator=(u128 v) {
		return *this = poly(v);
	}
	poly &operator=(nfl::uniform const &m) {
		set(m);
		return *this;
	}
	poly &operator=(nfl::ZO_dist const &m) {
		set(m);
		return *this;
	}
	poly &operator=(nfl::hwt_dist const &m) {
		set(m);
		return *this;
	}

	static value_type get_modulus(size_t) {
		return MODULUS;
	}
	static const mpz_t &moduli_product() {
		return modulus_mpz();
	}
	static constexpr size_t bits_in_moduli_product() {
		return Q_BITS;
	}

	value_type &operator()(size_t, size_t i) {
		return _data[i];
	}
	value_type const &operator()(size_t, size_t i) const {
		return _data[i];
	}
	value_type *data() {
		return _data;
	}
	value_type const *data() const {
		return _data;
	}
	value_type *begin() {
		return _data;
	}
	value_type *end() {
		return _data + Degree;
	}
	value_type const *begin() const {
		return _data;
	}
	value_type const *end() const {
		return _data + Degree;
	}

	/* Uniform in [0, q), by rejection on 61-bit words, of which q is 0.62. */
	void set(nfl::uniform const &) {
		uint64_t buf[64];
		size_t i = 0, k = 64;

		while (i < Degree) {
			if (k == 64) {
				nfl::fastrandombytes((unsigned char *) buf, sizeof(buf));
				k = 0;
			}
			uint64_t x = buf[k++] & (((uint64_t) 1 << Q_BITS) - 1);
			if (x < Q) {
				_data[i++] = x;
			}
		}
	}

	/* +-1 with probability rho / 256 each half, else 0, as NFLlib's ZO_dist. */
	void set(nfl::ZO_dist const &m) {
		uint8_t rnd[Degree];

		nfl::fastrandombytes(rnd, sizeof(rnd));
		for (size_t i = 0; i < Degree; i++) {
			_data[i] = rnd[i] <= m.rho ? ((rnd[i] & 2) ? Q - 1 : 1) : 0;
		}
	}

	/* hwt coefficients +-1 at uniform positions, the others 0, as NFLlib's
	 * hwt_dist: reservoir sampling of the positions, then a sign each. */
	void set(nfl::hwt_dist const &m) {
		if (m.hwt == 0 || m.hwt > Degree) {
			throw std::runtime_error("zq: hwt_dist weight out of range");
		}
		std::vector<size_t> hit(m.hwt), rnd(m.hwt);
		std::iota(hit.begin(), hit.end(), 0U);
		auto ptr = rnd.end();
		for (size_t k = m.hwt; k < Degree; ++k) {
			size_t pos;
			const size_t lim = std::numeric_limits<size_t>::max() / k;
			for (;;) {
				if (ptr == rnd.end()) {
					nfl::fastrandombytes((unsigned char *) rnd.data(),
							rnd.size() * sizeof(size_t));
					ptr = rnd.begin();
				}
				pos = *ptr++;
				if (pos <= lim * k) {
					pos %= k;
					break;
				}
			}
			if (pos < m.hwt) {
				hit[pos] = k;
			}
		}
		std::memset(_data, 0, sizeof(_data));
		nfl::fastrandombytes((unsigned char *) rnd.data(),
				rnd.size() * sizeof(size_t));
		for (size_t j = 0; j < hit.size(); j++) {
			_data[hit[j]] = (rnd[j] & 2) ? 1 : Q - 1;
		}
	}

	/* Negacyclic NTT, in place: coefficients to evaluations at the odd powers
	 * of psi, in bit-reversed order. */
	void ntt_pow_phi() {
		const ntt_tables<Degree> &t = ntt_tables<Degree>::get();
		size_t k = 1;
		for (size_t len = Degree / 2; len >= 1; len >>= 1) {
			for (size_t start = 0; start < Degree; start += 2 * len) {
				const uint64_t z = t.fwd[k], zp = t.fwdp[k];
				k++;
				for (size_t j = start; j < start + len; j++) {
					const uint64_t u = _data[j], v = mul_shoup(_data[j + len], z, zp);
					_data[j] = add(u, v);
					_data[j + len] = sub(u, v);
				}
			}
		}
	}

	void invntt_pow_invphi() {
		const ntt_tables<Degree> &t = ntt_tables<Degree>::get();
		for (size_t len = 1; len < Degree; len <<= 1) {
			/* Undo the forward butterflies of this level, block by block. */
			size_t k = Degree / (2 * len);
			for (size_t start = 0; start < Degree; start += 2 * len) {
				const uint64_t z = t.bwd[k], zp = t.bwdp[k];
				k++;
				for (size_t j = start; j < start + len; j++) {
					const uint64_t u = _data[j], v = _data[j + len];
					_data[j] = add(u, v);
					_data[j + len] = mul_shoup(sub(u, v), z, zp);
				}
			}
		}
		for (size_t j = 0; j < Degree; j++) {
			_data[j] = mul_shoup(_data[j], t.ninv, t.ninvp);
		}
	}

	/* The coefficients as integers in [0, q) (or values, in the NTT domain). */
	template <class A> void poly2mpz(A &out) const {
		for (size_t i = 0; i < Degree; i++) {
			mpz_set_ui(out[i], _data[i]);
		}
	}

	/* From integers, reduced mod q (negative ones too). */
	template <class A> void mpz2poly(A const &in) {
		for (size_t i = 0; i < Degree; i++) {
			_data[i] = mpz_fdiv_ui(in[i], Q);
		}
	}

	poly &operator+=(poly const &b) {
		for (size_t i = 0; i < Degree; i++) {
			_data[i] = add(_data[i], b._data[i]);
		}
		return *this;
	}
	poly &operator-=(poly const &b) {
		for (size_t i = 0; i < Degree; i++) {
			_data[i] = sub(_data[i], b._data[i]);
		}
		return *this;
	}
	poly &operator*=(poly const &b) {
		for (size_t i = 0; i < Degree; i++) {
			_data[i] = mul(_data[i], b._data[i]);
		}
		return *this;
	}
	friend poly operator+(poly a, poly const &b) {
		return a += b;
	}
	friend poly operator-(poly a, poly const &b) {
		return a -= b;
	}
	friend poly operator*(poly a, poly const &b) {
		return a *= b;
	}
	friend poly operator-(poly a) {
		for (size_t i = 0; i < Degree; i++) {
			a._data[i] = neg(a._data[i]);
		}
		return a;
	}
	/* Exact, unlike NFLlib's element-wise operator==. */
	friend bool operator==(poly const &a, poly const &b) {
		return std::memcmp(a._data, b._data, sizeof(a._data)) == 0;
	}
	friend bool operator!=(poly const &a, poly const &b) {
		return !(a == b);
	}

  private:
	alignas(32) value_type _data[Degree];
};

}	/* namespace zq */

#endif /* ZQ_HPP */

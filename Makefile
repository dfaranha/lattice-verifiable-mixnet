CPP      = g++

# The GNU dialect is required for the `Q` suffix on __float128 literals in
# param.h, so the language level is pinned.
STD      = -std=gnu++17

# A params::poly_q is 64 KiB, so it is very easy to write a function whose
# locals silently overflow the stack. Fail loudly instead: 4 MiB is half the
# usual default limit, and every function here is well under it.
WARN     = -Wall -Wframe-larger-than=4194304
OPT      = -O3 -march=native -mtune=native -flto
INCLUDE  = -I include
DEFINE   =
# Extra defines for a build, e.g. make CONFIG="-DTAU=10 -DNTI=8" to shrink the
# proofs enough to run them on a machine without tens of gigabytes of RAM.
CONFIG   =
CFLAGS   = $(STD) $(OPT) $(WARN) -ggdb $(INCLUDE) $(DEFINE) $(CONFIG) -MMD -MP

LIBS     = -lgmp -lmpfr -lquadmath
# Only pismall uses FLINT, for GR(q,2) scalar arithmetic and for the dense
# polynomials over Z_q that are not in the NTT domain. shuffle inherits the
# dependency by linking pismall for the membership sub-proof; everything else
# works through zq, so linking it everywhere only obscured which binary
# actually depends on it.
FLINT    = -lflint

# LaZer, for the voter's ballot proof (src/ballot_proof.c), is the submodule
# third_party/lazer: branch skip-zeros of dfaranha/lazer, LaZer with fixes and
# speed-ups. Its own Makefile builds it on first use, HEXL included; fetch it
# with git submodule update --init third_party/lazer. The ballot proof is C,
# compiled with CC against LaZer's headers; the C++ code calls it through
# include/ballot_proof.h.
CC       = gcc
# The codebases side by side in one directory share one LaZer: ../lazer, the
# same branch, is used instead of the submodule when it is there.
LAZER ?= $(if $(wildcard ../lazer/Makefile),../lazer,third_party/lazer)
LAZER_LIB = $(LAZER)/liblazer.a
HEXL_LIB = $(LAZER)/third_party/hexl-development/build/hexl/lib64/libhexl.a
LAZER_LIBS = $(LAZER_LIB) $(HEXL_LIB) -lmpfr -lgmp -lstdc++
CCFLAGS  = -O3 -march=native -mtune=native -Wall -Wextra -ggdb -I include -I $(LAZER)

OBJ      = obj
BIN      = bdlop bgv shuffle pismall pibnd voting improved

# The objects bake MSGS, SIZE and the amortization parameters in, and make has
# no way to notice that CONFIG changed since they were built: it compares
# timestamps against the sources, which have not moved. Without this, building
# at one MSGS and then another silently links objects compiled for the first,
# and what you get is an assertion at best. Record CONFIG in a stamp that every
# object depends on, rewritten only when it actually changes so that repeated
# builds at the same settings still do nothing.
# The first rule below is the config stamp, and its target contains a slash, so
# make would take it as the default goal and a bare `make` would build nothing.
.DEFAULT_GOAL := all

STAMP    = $(OBJ)/.config
.PHONY: FORCE
$(STAMP): FORCE | $(OBJ)
	@printf '%s' '$(CONFIG)' | cmp -s - $@ 2>/dev/null || printf '%s' '$(CONFIG)' > $@

BLAKE3_SRC = src/blake3/blake3.c src/blake3/blake3_dispatch.c \
             src/blake3/blake3_portable.c \
             src/blake3/blake3_sse2_x86-64_unix.S \
             src/blake3/blake3_sse41_x86-64_unix.S \
             src/blake3/blake3_avx2_x86-64_unix.S \
             src/blake3/blake3_avx512_x86-64_unix.S
BLAKE3   = $(OBJ)/blake3.o
COMMON   = $(OBJ)/test.o $(OBJ)/bench.o $(OBJ)/cpucycles.o \
           $(OBJ)/fastrandombytes.o $(OBJ)/randombytes.o

.PHONY: all clean
.SECONDARY:

all: $(BIN)

$(OBJ):
	mkdir -p $(OBJ)

# Support code, compiled once and shared by every binary.
$(OBJ)/%.o: src/%.c $(STAMP) | $(OBJ)
	$(CPP) $(CFLAGS) -c $< -o $@

$(OBJ)/%.o: src/%.cpp $(STAMP) | $(OBJ)
	$(CPP) $(CFLAGS) -c $< -o $@

# LaZer's library and HEXL, built by LaZer's Makefile.
$(LAZER_LIB):
	$(MAKE) -C $(LAZER) liblazer.a
$(HEXL_LIB): $(LAZER_LIB)

# The ballot proof, in C against LaZer (its parameters: lazer/ballot.h,
# generated from lazer/ballot.py by LaZer's lin-codegen.sage).
$(OBJ)/ballot_proof.o: src/ballot_proof.c include/ballot_proof.h lazer/ballot.h \
		$(LAZER_LIB) | $(OBJ)
	$(CC) $(CCFLAGS) -c $< -o $@

# BLAKE3 is bundled as a mix of C and assembly; keep it in a single object.
$(BLAKE3): $(BLAKE3_SRC) | $(OBJ)
	$(CPP) $(CFLAGS) -r -nostdlib $(BLAKE3_SRC) -o $@

# The standalone pismall proves a relation of R = HEIGHT + 2 rows and so commits
# to SIZE=3 messages; every other binary keeps the default SIZE. The two
# configurations must not share an object file, or whichever target is built
# last silently links the wrong one.
#
# shuffle used to be built at SIZE=3 as well, back when its membership relation
# was the monomial one and also had HEIGHT + 2 rows. It must not be: BDLOP hides
# only while WIDTH > HEIGHT + SIZE, and at WIDTH = 4, HEIGHT = 1 that leaves no
# margin at SIZE = 3. With g(i) = i the relation is HEIGHT + 1 rows, so the
# default SIZE = 2 is enough and the margin is back.
$(OBJ)/bdlop-size3.o: src/bdlop.cpp $(STAMP) | $(OBJ)
	$(CPP) $(CFLAGS) -DSIZE=3 -c $< -o $@

# pismall as a library, for the proof that each committed sigma_i is a ring
# constant. The proof is amortized over exactly the MSGS relations the shuffle
# has, rounded up to the power of two its interpolation nodes need, and takes
# the shape of a commitment equation rather than the mix-net's own.
$(OBJ)/pismall-const.o: src/pismall.cpp $(STAMP) | $(OBJ)
	$(CPP) $(CFLAGS) -UTAU -DTAU='AEX_PAD2(MSGS)' \
		-DPISMALL_R='(HEIGHT+1)' -DPISMALL_V='(WIDTH+1)' -c $< -o $@

# pismall again, at the mix-net's own relation (R = HEIGHT + 2 rows, V = WIDTH +
# 3 REENC_DIGITS components, set in the source under PISMALL_MIX): the proof
# that each re-encryption adds an encryption of zero with short randomness. Amortized like the one above over
# the MSGS re-encryptions of a mix server, padded to a power of two.
$(OBJ)/pismall-mix.o: src/pismall.cpp $(STAMP) | $(OBJ)
	$(CPP) $(CFLAGS) -UTAU -DTAU='AEX_PAD2(MSGS)' -DPISMALL_MIX -c $< -o $@

# pibnd as a library, for the norm bound a composite q needed next to the
# constant-membership proof; the shuffle calls it only when built with
# CONFIG=-DSHUFFLE_PIBND=1. Its relation is the commitment equation, so V is
# WIDTH + 1 rather than the HEIGHT + 3 of the mix-net's own instance, and it
# needs no padding: the amortization parameter is MSGS itself.
$(OBJ)/pibnd-short.o: src/pibnd.cpp $(STAMP) | $(OBJ)
	$(CPP) $(CFLAGS) -DPIBND_SHORT -c $< -o $@

# pibnd again, for the trustees' proofs of correct decryption: the same
# commitment relation, its last row the flooding noise E_j, from D_{SIGMA_F}.
$(OBJ)/pibnd-dec.o: src/pibnd.cpp $(STAMP) | $(OBJ)
	$(CPP) $(CFLAGS) -DPIBND_DEC -c $< -o $@

# BGV draws its key and randomness from the discrete Gaussian sampler of
# src/sample_z_small.c, and keys the trustees' flooding noise with BLAKE3, so
# whatever links bgv links those too.
SAMPLERS = $(OBJ)/sample_z_small.o $(OBJ)/sample_z_large.o

bdlop: src/bdlop.cpp $(OBJ)/bgv.o $(SAMPLERS) $(COMMON) $(BLAKE3) $(STAMP)
	$(CPP) $(CFLAGS) -DMAIN src/bdlop.cpp $(OBJ)/bgv.o $(SAMPLERS) $(COMMON) \
		$(BLAKE3) -o $@ $(LIBS)

bgv: src/bgv.cpp $(SAMPLERS) $(COMMON) $(BLAKE3) $(STAMP)
	$(CPP) $(CFLAGS) -DMAIN src/bgv.cpp $(SAMPLERS) $(COMMON) $(BLAKE3) \
		-o $@ $(LIBS)

shuffle: src/shuffle.cpp $(OBJ)/bdlop.o $(OBJ)/pismall-const.o \
		$(OBJ)/pibnd-short.o $(OBJ)/sample_z_small.o $(OBJ)/sample_z_large.o \
		$(COMMON) $(BLAKE3) $(STAMP)
	$(CPP) $(CFLAGS) -DMAIN src/shuffle.cpp $(OBJ)/bdlop.o \
		$(OBJ)/pismall-const.o $(OBJ)/pibnd-short.o $(OBJ)/sample_z_small.o \
		$(OBJ)/sample_z_large.o $(COMMON) $(BLAKE3) -o $@ $(LIBS) $(FLINT)

# The mix-net end to end: voters, mix servers and trustees. It includes
# src/shuffle.cpp, without MAIN, for the proof of shuffle, so it links what
# shuffle links plus the distributed BGV of src/bgv.cpp, and the second builds
# of pismall and pibnd for the proofs of re-encryption and of decryption.
voting: src/voting.cpp src/shuffle.cpp $(OBJ)/bdlop.o $(OBJ)/bgv.o \
		$(OBJ)/pismall-const.o $(OBJ)/pismall-mix.o $(OBJ)/pibnd-short.o \
		$(OBJ)/pibnd-dec.o $(OBJ)/sample_z_small.o \
		$(OBJ)/sample_z_large.o $(OBJ)/ballot_proof.o $(COMMON) $(BLAKE3) $(STAMP)
	$(CPP) $(CFLAGS) src/voting.cpp $(OBJ)/bdlop.o $(OBJ)/bgv.o \
		$(OBJ)/pismall-const.o $(OBJ)/pismall-mix.o $(OBJ)/pibnd-short.o \
		$(OBJ)/pibnd-dec.o $(OBJ)/sample_z_small.o \
		$(OBJ)/sample_z_large.o $(OBJ)/ballot_proof.o $(COMMON) $(BLAKE3) -o $@ \
		$(LIBS) $(LAZER_LIBS) $(FLINT)

pismall: src/pismall.cpp $(OBJ)/bdlop-size3.o $(COMMON) $(BLAKE3) $(STAMP)
	$(CPP) $(CFLAGS) -DSIZE=3 -DMAIN src/pismall.cpp \
		$(OBJ)/bdlop-size3.o $(COMMON) $(BLAKE3) -o $@ $(LIBS) $(FLINT)

pibnd: src/pibnd.cpp $(OBJ)/sample_z_small.o $(OBJ)/sample_z_large.o $(COMMON) $(BLAKE3) $(STAMP)
	$(CPP) $(CFLAGS) -DMAIN src/pibnd.cpp $(OBJ)/sample_z_small.o \
		$(OBJ)/sample_z_large.o $(COMMON) $(BLAKE3) -o $@ $(LIBS)

# The improved [ABGS23] scheme (PLAN-IMPROVED.md), a different scheme from the
# BGV mix-net above and a binary of its own: MLWE over Z_q[X]/(X^256 + 1),
# q = 78029075837, rank 7 (src/improved/, include/improved/). Its LNP proofs
# go through LaZer like the ballot proof above (src/improved/lnp.c, C), with
# parameters generated from lazer/improved_{key,ballot,dec}.py
# by LaZer's lin-codegen.sage. It needs neither FLINT nor BLAKE3.
IMP_OBJ  = $(OBJ)/improved-rq.o $(OBJ)/improved-scheme.o $(OBJ)/improved-flood.o \
	   $(OBJ)/improved-mix.o $(OBJ)/improved-lnp.o $(OBJ)/improved-mixlnp.o

$(OBJ)/improved-%.o: src/improved/%.cpp $(STAMP) | $(OBJ)
	$(CPP) $(CFLAGS) -c $< -o $@

$(OBJ)/improved-lnp.o: src/improved/lnp.c include/improved/lnp.h src/improved/lnp_norms.h \
		lazer/improved_key.h lazer/improved_ballot.h lazer/improved_dec.h \
		$(LAZER_LIB) | $(OBJ)
	$(CC) $(CCFLAGS) -c $< -o $@

# The mixing proof drives LaZer's LNP toolbox directly (quadratic relations),
# with parameters lazer/improved_mix.h from lazer/improved_mix.py by the local
# copy of the toolbox codegen in lazer/codegen/ (see PLAN-IMPROVED.md).
$(OBJ)/improved-mixlnp.o: src/improved/mixlnp.c include/improved/mixlnp.h src/improved/lnp_norms.h \
		include/improved/lnp.h lazer/improved_mix.h $(LAZER_LIB) | $(OBJ)
	$(CC) $(CCFLAGS) -c $< -o $@

improved: src/improved/improved.cpp $(IMP_OBJ) $(OBJ)/sample_z_small.o \
		$(COMMON) $(STAMP)
	$(CPP) $(CFLAGS) src/improved/improved.cpp $(IMP_OBJ) \
		$(OBJ)/sample_z_small.o $(COMMON) -o $@ $(LIBS) $(LAZER_LIBS)

clean:
	rm -rf $(OBJ) $(BIN)

# The object rules drop their dependency files in $(OBJ); the rules that compile
# and link a binary from its source in one step drop theirs next to the binary,
# in the working directory. Both sets have to be included or editing a header
# leaves the binaries stale, which is silent and costs a debugging session.
-include $(wildcard $(OBJ)/*.d) $(wildcard *.d)

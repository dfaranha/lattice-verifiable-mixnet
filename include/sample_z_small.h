/* ****************************** *
 * Implemented by Raymond K. ZHAO *
 *                                *
 * Integer samplers               *
 * ****************************** */
 
#ifndef _SAMPLE_Z_SMALL_H
#define _SAMPLE_Z_SMALL_H

#include "poly.h"

int64_t sample_z(const double center, const double sigma);
/* Drop the bytes sample_z() holds from the stream, so that the next sample
 * draws afresh from it: before and after keying the stream with a seed whose
 * samples must not mix with another's. */
void sample_z_flush(void);
void sample_e(POLY_64 *out);
void sample_0z(POLY_64 *sample);

#endif

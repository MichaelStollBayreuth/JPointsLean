/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import JPoints.Fast.Cli
public import JPoints.Fast.Region
public import JPoints.Fast.Search
public import JPoints.Fast.Tables
public import JPoints.Fast.Words

/-!
# The fast search

The fast search of the program `j-points-lean`, on Lean core, `Std` and the model only: a sieve
that lists the points of the brute-force reference `JPoints.bruteForce` in their order.

* `JPoints.Fast.Words`: words of 64 bits in byte arrays, the trailing zeros of a word and Euclid's
  algorithm.
* `JPoints.Fast.Tables`: the tables of the curve modulo the odd primes, and the long table of the
  words of the classes modulo the word primes.
* `JPoints.Fast.Region`: the intervals of the real region on which `f < 0`, and the cuts of the
  rows by them.
* `JPoints.Fast.Search`: the passes of the search, `JPoints.Fast.fastPointsWith` and
  `JPoints.Fast.fastFirstWith` for a tuning (`JPoints.Fast.Tuning`), and `JPoints.Fast.fastPoints`
  and `JPoints.Fast.fastFirst` for the default one.
* `JPoints.Fast.Cli`: the program `j-points-lean`.
-/

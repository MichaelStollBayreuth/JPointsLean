/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

import JPoints.Fast

/-!
# The executable `j-points-lean`

The root of the Lake target `j-points-lean`, the program of the fast search
(`JPoints.Fast.Cli.run`): it prints the points that `j-points 'a_0 a_1 ... a_d' H -q` prints, with
the options `-a`, `-w W` and `-1`, one per line; `-q` changes nothing, and the options `-t2`, `-tw`,
`-tb`, `-tr` and `-tL` tune the search without changing its output (`JPoints.Fast.Tuning`). It
imports only the fast search and the model.
-/

/-- The command-line program `j-points-lean`, `JPoints.Fast.Cli.run`. -/
public def main (args : List String) : IO UInt32 := JPoints.Fast.Cli.run args

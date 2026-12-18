import A52.Catalogue
import A52.Compact
import A52.Ideal

/-!
Learning a Hamiltonian with two long query times.

Theorem 1 is A52.paper_fixed_minimum. Corollary 2 is A52.paper_local.
A52.catalogue expands the statement with the measured probabilities,
integer update, decoded estimates and costs written out.
A52.design chooses the integer parameters. A52.Plan.execution specifies the
bit interfaces, the two forward times and the received circuits.
A52.Plan.accurate evaluates the simultaneous accuracy event on the answer
bits with the product of the measured branch probabilities.

A52.Compact supports the optional numerical tests. A52.Ideal preserves
the older, unrounded comparison theorem. Neither is used by A52.Paper.
-/

#print axioms A52.paper_fixed_minimum
#print axioms A52.paper_local
#print axioms A52.catalogue

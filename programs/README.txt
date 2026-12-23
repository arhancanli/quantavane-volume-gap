Programs for "A second proof, checked in Lean 4, of Fitch's theorem that the Ashtekar-Lewandowski volume operator has no gap" (Arhan Canli, Quantavane)
https://github.com/arhancanli/quantavane-volume-gap

Python 3 standard library only, no other package. All tests use integers and fractions; no test uses floating point.

1. python3 tensor_check.py        about 2 seconds
   Builds the operator from its definition, the sum over all ten triples of edges with the signs taken from the integer tangent
   vectors of the paper, on the full tensor product of the five spins, restricts it to total spin zero, and compares the
   characteristic polynomial and the determinant with those of the tridiagonal matrix of the paper, for n = 2, 3, 4, 5.
   It also checks one six-valent vertex with two edges that share a tangent.
   Expected last line: ALL CHECKS PASSED

2. python3 closed_forms.py        about 1 second
   For n = 2..60: the matrix entries from Heron's formula, the factorisation, the determinant, every entry of the inverse, and the
   bounds on the first two eigenvalues (by counting eigenvalues exactly). Prints the values of the table of the paper.
   Expected last line: ALL CHECKS PASSED

The programs check finitely many n. The statements for all n are proved in the paper.

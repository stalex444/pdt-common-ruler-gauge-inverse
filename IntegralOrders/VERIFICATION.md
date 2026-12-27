# Local verification

The Lean release is 4.35.0-rc2. Mathlib is pinned at
065356127b1dc0016f66b7283ce0ce2c4055aa55. The checked sources use only
Mathlib and Lean. The independent Python diagnostic needs SymPy.

## Reproduction

In the IntegralOrders directory, run the following with the pinned Lean release.

~~~sh
bash scripts/verify.sh
python3 scripts/diagnostic.py
~~~

The script uses the normal Lake Comparator sandbox. The parent repository
supplies the MIT licence. The project has its own Lake manifest,
Challenge, Solution, formalization metadata and Comparator configuration.

## Checked statements

The local build of Challenge, Solution and Axioms succeeded, using local
package paths for the pinned builds. The committed manifest uses public Git
URLs. There are five intentional holes in the stand-alone Challenge.
There are no holes in the solutions or definitions.

~~~text
'GaugeOrders.integral_classification' depends on axioms: [propext, Quot.sound]
'GaugeOrders.sharp_correction' depends on axioms: [propext, Classical.choice, Quot.sound]
'GaugeOrders.binary_period' depends on axioms: [propext, Classical.choice, Quot.sound]
'GaugeOrders.operator_identification' depends on axioms: [propext, Quot.sound]
'GaugeOrders.ratio_characterization' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

## Independent matrix diagnostic

The script constructs the two companion matrices, verifies the cleared
ratio identity, computes Hermite and Smith forms and checks invariance
under multiplication. The following table records the indices of the
integer spans of all monomials of total degree at most four or five.
The extra degree-four column comes only from the diagnostic.

| Pair | Through degree 4 | Through degree 5 |
|---|---:|---:|
| E, W | 8192 | 4096 |
| E, T | 4 | 1 |
| W, T | 4 | 1 |
| U, W | 2 | 1 |

The diagnostic reproduces the invariant factors 1,1,1,2,2,2,2,2,2,4,4,4
for the first pair. It also checks the label counts at moduli zero through
256 and checks the binary seed condition through exponent 315. Lean proves
the corresponding classification without a cutoff on the modulus,
exponent or number of applications of a multiplier. The instruction count
in this diagnostic has no physical time interpretation.

## Comparator

The stand-alone Challenge was exported independently of the Solution.
Both exports used the Comparator targets and permitted axioms together
with the primitive targets for this Lean version. A first comparison
detected a mismatch in an auxiliary proof generated inside the residue
definition. The final source uses a direct bound on the integer remainder
in both modules. The revised definition preserves the same residues.

Final export SHA-256 values

~~~text
fb09b9d75d59c55040e36c0de808563c1501e98b51f0b4a0cc967324550d9e1f  Challenge
8576cee158b2eb55c4f6099fdecafaeb32ca90b066d0edd042546823c1ff16ae  Solution
~~~

Local Lake Comparator matched the five declarations and Lean's default
kernel accepted the solution. The workspace does not support the normal
Bubblewrap network namespace, so this diagnostic used the two local
exports without Comparator sandboxing. It does not attest to the
security or outcome of the registry run.

~~~text
WARNING: Sandbox disabled, this run is not trustworthy.
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
~~~

NanoDa also accepted the final Solution export locally. The metadata
and source checks used the PalomarSubmission checkout available in the
workspace together with the v0.4 metadata schema. They passed. Palomar
performs its own independent verification and review.

The bundled con-ron accepted 13,347 declarations in verified mode.
The bundled con-ron and Palomar's release override for this toolchain
are different builds. Only the registry can report its mandatory second
kernel verdict under its own pinned policy.

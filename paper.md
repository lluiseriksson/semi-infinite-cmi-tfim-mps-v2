AIRR.SCIENCE · ARR-2026-7X027P5YTZ9M88CK v2 [Quantum Physics] 2026-12-08

Semi-Infinite Conditional Mutual Information in 1D
Quantum Spin Chains: Universal Quadratic Decay
Law, Parity-Sector Separation, Pre-Asymptotic
Estimator Bias, and Exact Free-Fermion TFIM
Verification
Lluis Eriksson
Independent Researcher, Östersund, Sweden
editor@airr.science

December 8, 2026

(Version 2; AIRR.SCIENCE Record ARR-2026-7X027P5YTZ9M88CK)
Abstract

We establish a self-contained mathematical, formally verified, and exact-arithmetic framework for the semi-infinite conditional mutual information (CMI) I(A : C | B(w)) =
S(AB) + S(BC) − S(B) − S(ABC) separating two semi-infinite half-chains A, C by a contiguous collar B(w) of width w in one-dimensional pure quantum spin chains. This Version 2 upgrade substantially replaces and expands the archived Version 1 numerical note of
ARR-2026-7X027P5YTZ9M88CK, resolving every structural, physical, and reproducibility gap
identified in its prior assessments. All algebraic results are machine-checked in a standalone zeroMathlib Lean 4.36.0 formalization (38 audited theorems across SemiInfiniteCMICore.lean
and MPSParitySeparation.lean, compiled with -DwarningAsError=true, zero sorry, zero
native_decide, and axioms strictly within [propext, Classical.choice, Quot.sound]),
corroborated by an AST-audited zero-float exact rational/symbolic Python/SymPy suite (6
suites, 7/7 pytest -W error) and a 50-digit thermodynamic-limit (L = ∞) free-fermion
Toeplitz–CTM benchmark in public MIT repository https://github.com/lluiseriksson/
semi-infinite-cmi-tfim-mps-v2 (tag v1.0.1).
Our results organize into four interconnected pillars: (1) Semi-infinite cancellation, two-site
averaging, SSA convexity, and cat-state obstruction: we prove exact odd-width cancellation
under two-site unit-cell periodicity, isolate the exact even-width systematic bias ∆even = S1 −S0
incurred when S(B(w)) is not shift-averaged (and its cancellation under two-shift averaging),
establish strong-subadditivity monotonicity, discrete convexity ∆2 I(w) ≥ 0, and telescoping,
and prove the exact symmetric cat-state obstruction Isym (w) → ln 2 > 0 in the ferromagnetic
phase (0 < h < 1). (2) Universal quadratic decay law and Z2 -parity sector separation: via the
exact χ2 × χ2 boundary-state isomorphism I(A : C | B(w)) = D(σLR (w) ∥ σL ⊗ σR ) with exact
marginal preservation TrL δ(w) = TrR δ(w) = 0, we prove that the first-order entropy variation
vanishes identically, forcing the universal factor-of-2 law ξCMI = ξfull /2. For right-canonical
χ = 2 Z2 -symmetric MPS we prove an exact d = 2 no-even-dominance constraint λe = λ+ λ− ,
2w
2w
an exact (p0 , p1 )-independent KMS χ2 -divergence identity χ2KMS (w) = λ2w
e +λ+ +λ− , a closed1 2w
form Bell-diagonal family satisfying the non-asymptotic sandwich 2 λmax ≤ I(A : C | B(w)) ≤
3λ2w
max , and exact rational witnesses separating all three parity regimes (odd-dominated, exact
TFIM double-factor-of-2 coincidence, even-dominated) plus a zero-even-sector counterexample
(λe = 0, λ+ = 24/25). This resolves Version 1’s central misidentification: its observed
(early)
TeNPy
ξrec
≈ ξcorr
arose from a double cancellation between the universal quadratic halving
ξCMI = ξz /2 and TeNPy’s parity-even sector restriction ξeven = ξz /2. (3) Pre-asymptotic
estimator theory: we prove exact two- and three-mode Turán log-convexity (R(w + 1) > R(w)),
prove that power-law prefactors I(w) = Cw−γ e−α∞ w force every finite-window OLS rate
α̂ > α∞ to fail asymptotically as an A-CMI certificate, and introduce the half-shifted Richardson
estimator αsafe (w) = (w + 32 )r(w + 1) − (w + 12 )r(w), proving via an exact polynomial artanh
bracket (160w3 + 628w2 + 788w + 317 > 0) that αsafe (w) < α∞ strictly for all w ≥ 1 with

1

O(w−3 ) accuracy on pure power-law-prefactored exponentials. (4) Exact thermodynamiclimit 1D TFIM verification: we derive exact rational Toeplitz perturbation series yielding
1 −4
ITFIM (1; h) = ln82 h−2 + O(h−4 ln h) and ITFIM (2; h) = 16
h + O(h−6 ln h), present a 50-digit
L = ∞ phase scan (h ∈ {3.0, 2.0, 1.5, 1.2, 1.05, 1.005}, w = 1 . . . 40) demonstrating a 950×
decay-rate error reduction at h = 1.5 (7.32% → 0.0077%), and reconcile every Version 1 Table 1
datum quantitatively.

Keywords: conditional mutual information, approximate quantum Markov chain, matrix product
states, transverse-field Ising model, transfer-matrix parity sectors, χ2 -divergence, Richardson
extrapolation, Lean 4 formal verification.

1

Introduction and Claim-Boundary Architecture

Approximate quantum Markov structure—quantified by the conditional mutual information (CMI)
I(A : C | B(w)) = S(AB)+S(BC)−S(B)−S(ABC) across a tripartition A∪B(w)∪C—provides
an operational diagnostic of locality in many-body quantum states [1, 2, 3, 4, 5, 6]. By the Fawzi–
Renner recovery theorem [1] and its universal Petz-map refinements [3], small I(A : C | B(w))
guarantees the existence of a recovery channel RB→BC acting exclusively on the collar B(w) such
that the fidelity defect satisfies 1 − F (ρABC , (idA ⊗ RB→BC )(ρAB )) ≤ 12 I(A : C | B(w)). Within
the AIRR.SCIENCE recoverability program, exponential decay of CMI (I(A : C | B(w)) ≤ Ke−αw ,
the “A-CMI hypothesis”) supplies the falsifiable input to the closed recoverability lane of [7],
complementing finite-size Petz recovery distance analyses [8, 9, 10], lattice gauge theory diagnostics
[11], and split-inclusion modular bounds in algebraic quantum field theory [12, 13].
What Version 1 missed and why Version 2 is a complete reconstruction. Version 1
of ARR-2026-7X027P5YTZ9M88CK (archived January 2026) evaluated the pure-state semi-infinite
identity I(A : C | B(w)) = 2Scut − S(B(w)) in the 1D transverse-field Ising model (TFIM),
H = −J

X
i∈Z

z
σiz σi+1
−h

X

σix

(J = 1, h > 0),

(1)

i∈Z

at two field values (h = 1.5 and h = 1.005) and collar widths w ≤ 12 using TeNPy iDMRG.
Independent assessments of Version 1 identified five substantive shortcomings that blocked
acceptance:
(early)

TeNPy = 1.120 at
= 1.149 ≈ ξcorr
1. Sector misidentification of ξcorr : Version 1 interpreted ξrec
h = 1.5 as evidence that CMI decays at the transfer-matrix two-point correlation length,
overlooking that the true Z2 -odd spin correlation length is ξz = 1/ ln h = 2.4663 (and 200.50
at h = 1.005), whereas TeNPy’s parity-conserving correlation_length2() restricted to the
Z2 -even sector (ξeven = 1/(2 ln h) = 1.2332 and 100.25) with additional finite-χ downward
suppression.

2. Invalid A-CMI tail rate from finite-window OLS: Fitting ln I(w) over w ∈ [6, 11] at h = 1.5
yielded α̂ = 1/1.149 = 0.8703 > 2 ln(1.5) = 0.8109, which exceeds the true asymptotic decay
rate and therefore cannot certify an asymptotic A-CMI upper bound I(w) ≤ Ke−αw .
3. Unverified two-site unit-cell averaging and unquantified finite-χ/finite-L errors: Version 1
averaged Scut over two unit-cell cuts without proving when block-shift averaging of S(B(w)) is
required, omitted χ-convergence at h = 1.005, and compared against an L = 400 open chain
whose half-length L/2 = 200 ≈ ξz introduced boundary distortions.
4. Narrow scope and visual flattening: Only two fields up to w = 12 were reported, with no
exact analytical/MPS theory, no ferromagnetic phase analysis, and a shared y-axis [0, 25] that
visually flattened the gapped ξlocal (w) drift.
5. Reproducibility and hygiene gaps: Code listings and raw numerical tables were absent from the
manuscript PDF, relying on unlinked external scripts and legacy archive pointers.
2

Table 1:
Explicit claim-boundary and verification architecture matrix for
ARR-2026-7X027P5YTZ9M88CK (v2). Every theorem and table in this paper is assigned to
its exact verification layer.
Component

Verification
Layer

Exact Scope Certified

Disclaimed /
Out of Scope

Pillar 1 (Sec. 2):
Pure cancellation, 2site averaging, SSA,
GHZ, A-CMI bridge

Lean 4.36.0 (11
thms) + Zero-float
SymPy (Suite 1)

Pure-state cancellation; odd/even unit-cell
averaging bias ∆even = S1 − S0 ; SSA monotonicity, discrete convexity, telescoping;
cat-state ln 2 floor; algebraic Fawzi–Renner
envelope.

Proof of Lieb–
Ruskai
SSA
[14] and Fawzi–
Renner [1] (cited
external inputs).

Pillar 2 (Sec. 3):
Universal ξCMI =
ξfull /2 law & 3regime Z2 -MPS separation

Lean 4.36.0 (16
thms) + Zero-float
SymPy (Suites 2–
3)

Exact d = 2, χ = 2 constraint λe = λ+ λ− ;
Cauchy–Schwarz gap; X-state marginal
preservation; p-independent χ2KMS identity;
Bell-diagonal positivity, χ2 & parity projec2w
tions, non-asymptotic 12 λ2w
max ≤ I ≤ 3λmax
sandwich; Regimes A/B/C & zero-even witness; direct 2w /3w charpoly match.

Formalizing
ln/Pinsker/Petz–
Rényi calculus in
Lean (cited [15],
verified analytically in prose);
general χ > 2
non-normal Jordan blocks.

Pillar 3 (Sec. 4):
Pre-asymptotic
ξlocal (w) & halfshifted Richardson
αsafe (w)

Lean 4.36.0 (10
thms) + Zero-float
SymPy (Suite 4)

Two/three-mode Turán identities; R(w +
1) > R(w) & q2 < R(w) < q1 ; naive powerlaw overestimation; exact cubic polynomial
proof (160w3 + 628w2 + 788w + 317 > 0)
of αsafe (w) < α∞ & O(w−3 ) cap under the
artanh bracket.

Subleading
O(1/w) TFIM
amplitude corrections (explicitly
analyzed
in
Sec. 5); formal
analytic
proof
of artanh series
convergence.

Pillar 4 (Sec. 5): Lean 4.36.0 (1 thm)
Exact L = ∞ + Zero-float SymPy
1D TFIM Toeplitz– (Suites 5–6) + 50CTM & v1 audit
digit mpmath

Exact rational g0 , g±1 (k) series & w = Non-integrable
2 splitting identity (g1 + g−1 )2 ; leading 1D spin chains
1 −4
I(1; h) ∼ ln82 h−2 , I(2; h) ∼ 16
h ; exact (e.g. longitudinalL = 2 witness (h = 6/5); 50-digit L = ∞ field TFIM); conscan (h ∈ [1.005, 3.0], w ≤ 40) & full v1 tinuum AQFT
audit.
(addressed
in
[12, 13]).

Version 2 resolves every one of these five issues from first principles and replaces the numerical
note with a self-contained four-pillar mathematical study backed by machine-checked Lean 4.36.0
proofs, zero-float exact rational/symbolic SymPy certificates, and 50-digit thermodynamic-limit
(L = ∞) free-fermion Toeplitz–CTM benchmarks.

2

Pillar 1: Exact Semi-Infinite CMI Identity, Two-Site Averaging
Defect, SSA Convexity, and Cat-State Obstruction

Let ρABC = |Ψ⟩⟨Ψ| be a globally pure state on a bi-infinite 1D lattice partitioned contiguously
into a left semi-infinite half-chain A = (−∞, xL ), a finite collar B(w) = [xL , xL + w − 1] of width
w ≥ 1, and a right semi-infinite half-chain C = [xL + w, +∞), with finite bipartite entanglement
across every cut (S(A) < ∞, S(C) < ∞, as holds in any gapped 1D area-law phase [5]).
Theorem 2.1 (Semi-infinite pure-state cancellation and two-site unit-cell averaging). Assume
global purity (S(ABC) = 0) and complementary entropy symmetry (S(AB) = S(C), S(BC) =
S(A)).

3

(i) 1-site translation invariance: If every single-cut entropy equals Scut , then
I(A : C | B(w)) = 2Scut − S(B(w)).

(2)

(ii) 2-site unit-cell periodicity (odd width): Suppose the state is 2-site periodic with inequivalent
cut entropies S0 , S1 , average S̄ = 12 (S0 + S1 ), and shifted block entropies S (0) (w), S (1) (w). For
every odd w, a single block B (0) (w) has one cut of type 0 and one cut of type 1, so
I (0) (w) = S0 + S1 − S (0) (w) = 2S̄ − S (0) (w)

(3)

holds identically without shift-averaging S(B(w)).
(iii) 2-site unit-cell periodicity (even width bias and cure): For every even w, both boundaries of
B (0) (w) lie on cut 0, giving I (0) (w) = 2S0 − S (0) (w) and I (1) (w) = 2S1 − S (1) (w). Evaluating
the cut-averaged formula 2S̄ − S (0) (w) on a single block position incurs the exact systematic
bias

(0)
(0)
∆(0)
(w) = S1 − S0 ,
(4)
even := 2S̄ − S (w) − I
(0)

(and −∆even at shift 1). Averaging both cut entropies and both block starting positions cancels
the bias identically:
I
¯
I(w)
:=

(0) (w) + I (1) (w)

2

= 2S̄ −

S (0) (w) + S (1) (w)
.
2

(5)

Proof. All four identities follow directly from I(A : C|B) = S(AB) + S(BC) − S(B) − S(ABC)
upon substituting S(ABC) = 0, S(AB) = S(C), S(BC) = S(A), and the cut types of
the left and right endpoints of B (s) (w) modulo 2. Machine-checked in Lean 4.36.0 as semi_
infinite_pure_cmi_identity, two_site_odd_width_exact_cancellation, two_site_even_
width_unaveraged_bias, and two_site_even_width_averaged_exact.
Remark 2.2 (Resolution of Version 1’s unit-cell ambiguity). For a translation-invariant TFIM
(0)
ground state (h > 1), S0 = S1 holds in the exact thermodynamic limit, so ∆even = 0 at χ = ∞.
However, in finite-χ two-site iDMRG (such as TeNPy’s two-site unit cell used in Version 1),
truncation asymmetry can break S0 = S1 slightly; Theorem 2.1(iii) proves that exact cancellation
at even w requires averaging S(B(w)) over both starting sites whenever S0 ̸= S1 . For a dimerized
(0)
¯
rational witness (S0 , S1 , S (0) , S (1) ) = ( 13 , 56 , 12 , 67 ), ∆even = 12 whereas I(w)
= 13 (verified in Suite 1).
Proposition 2.3 (SSA monotonicity, discrete convexity, and telescoping). Let I(w) = 2Scut −
S(B(w)) and define the marginal block-entropy increment δ(w) := S(B(w + 1)) − S(B(w)). Then
I(w) − I(w + 1) = δ(w), and for all w, n ∈ N,
I(w) = I(w + n) +

n−1
X

δ(w + k).

(6)

k=0

Moreover, whenever S(B(w)) is monotonically non-decreasing (δ(w) ≥ 0) and satisfies Lieb–Ruskai
strong subadditivity [14] (δ(w +1) ≤ δ(w)), I(w) is monotonically non-increasing (I(w +1) ≤ I(w))
and discrete-convex:
∆2 I(w) := I(w + 2) − 2I(w + 1) + I(w) = δ(w) − δ(w + 1) ≥ 0.

(7)

Proof. Immediate from I(w) − I(w + 1) = S(B(w + 1)) − S(B(w)) = δ(w) and induction on n.
Machine-checked in Lean 4.36.0 (cmi_step_eq_marginal, cmi_antitone_of_monotone_block_
entropy, cmi_discrete_convex_of_ssa, cmi_telescoping_sum).

4

Proposition 2.4 (Ferromagnetic cat-state obstruction and algebraic A-CMI bridge). (i)
Symmetric cat-state obstruction: In the ferromagnetic phase (0 < h < 1) of Eq. (1), the
unique finite-volume Z2 -symmetric ground state |Ψsym ⟩ = √12 (|Ψ+ ⟩ + |Ψ− ⟩) is an equal
superposition of two macroscopically orthogonal symmetry-broken pure states |Ψ± ⟩. Across
sym
SB + ln 2, whereas for any finite collar B(w) at h > 0 the
any semi-infinite cut, Scut
= Scut
±
reduced states ρB(w) retain non-zero overlap, so S sym (B(w)) ≤ S SB (B(w)) + ln 2 (strict
for finite w when h > 0, approaching equality as w → ∞ and exact for all w at h = 0).
Consequently, the algebraic offset identity for ℓ = ln 2 gives
SB
Isym (w) ≥ 2(Scut
+ ℓ) − (S SB (B(w)) + ℓ) = ISB (w) + ℓ −−−−→ ln 2 > 0,
w→∞

(8)

with equality identically in the GHZ limit (h = 0, where Scut = S(B(w)) = ln 2 for every
w ≥ 1). Thus approximate Markov decay I(w) → 0 requires clustering: either the unique
paramagnetic ground state (h > 1, rate 2 ln h) or a symmetry-broken extremal ground state
SB =
|Ψ± ⟩ (0 < h < 1, where connected correlations are generated by kink pairs with ξfull
(2 ln(1/h))−1 and CMI decays at rate 4 ln(1/h), while Isym (w) − ln 2 decays at rate 2 ln(1/h)).
(ii) Algebraic Fawzi–Renner / A-CMI bridge: Define the recovery fidelity defect ∆F (w) :=
1 − F (ρABC , (idA ⊗ RB→BC )(ρAB )). If a recovery map satisfies the Fawzi–Renner bound
2∆F (w) ≤ I(A : C | B(w)) [1] and the state satisfies an A-CMI envelope I(A : C | B(w)) ≤
Kq w (q = e−α ∈ (0, 1), K > 0), then Kq w ≤ 2ε certifies
∆F (w) ≤ ε, giving the explicit

recovery width threshold w⋆ (ε) = max 1, ⌈α−1 ln(K/(2ε))⌉ .
Proof. Machine-checked algebraically in Lean 4.36.0 as symmetric_cat_state_cmi_obstruction,
ghz_exact_cmi_floor, and acmi_fidelity_threshold_bridge.

3

Pillar 2: Universal Quadratic Decay Law (ξCMI = ξfull /2) and
Exact Z2 -Parity Sector Separation

We now establish the central physical and mathematical result of Version 2: why semi-infinite
CMI in any gapped injective 1D MPS decays at twice the full transfer-matrix spectral gap, and
how this cleanly separates ξfull , ξCMI , and ξeven .

3.1

Boundary-State Isomorphism and Vanishing First-Order Entropy Variation

Let |Ψ⟩ be a translation-invariant injective MPS [16] with physical dimension d, bond dimension
χ, and site tensors {A(s) }ds=1 ⊂ Cχ×χ in right-canonical form:
E(X) :=

d
X

A(s) XA(s)† ,

E(Iχ ) = Iχ ,

E † (σL ) = σL ,

(9)

s=1
2

where σL > 0 (Tr σL = 1) is the unique left fixed point and the non-trivial eigenvalues {λα }χα=2
of E satisfy |λα | < 1. The full two-point correlation length is ξfull := (− ln λmax )−1 with λmax :=
maxα≥2 |λα |.
Cutting the infinite chain at the left and right boundaries of B(w) yields orthonormal rightinfinite Schmidt states {|Rk ⟩}χk=1 (by E(I) = I) and orthonormal left-infinite Schmidt states
√
{|Li ⟩}χi=1 with Schmidt weights pi (diagonalizing σL = diag(p1 , . . . , pχ )). Thus the reduced
P
density matrix ρB(w) = i,k |ψik (w)⟩⟨ψik (w)| is generated by the unnormalized block vectors
1/2

|ψik (w)⟩ = s1 ...sw (σL A(s1 ) · · · A(sw ) )ik |s1 . . . sw ⟩. By singular-value duality, the nonzero spectrum of ρB(w) coincides identically with the nonzero spectrum of the χ2 × χ2 Gram (boundary)
density matrix
P



σLR (w) (i,k),(j,l) := ⟨ψjl (w)|ψik (w)⟩ =
5

√

pi pj E w (|k⟩⟨l|) ij .


(10)

Taking partial traces directly from E w (I) = I and E †w (σL ) = σL yields exact marginal preservation
for every w ≥ 1:
TrL σLR (w) = σL⊤ =: σR ,

TrR σLR (w) = σL ,

S(σL ) = S(σR ) = Scut .

(11)

Consequently, the semi-infinite CMI equals the exact quantum relative entropy (mutual information)
of the χ2 × χ2 boundary state σLR (w) relative to the product of its fixed marginals σ0 := σL ⊗ σR :


I(A : C | B(w)) = 2Scut −S(σLR (w)) = S(σL )+S(σR )−S(σLR (w)) = D σLR (w) ∥ σL ⊗σR . (12)
Writing δ(w) := σLR (w)−σ0 = O(λw
max ), exact marginal preservation Eq. (11) enforces TrL δ(w) =
0 and TrR δ(w) = 0. Therefore, the first-order Fréchet variation of von Neumann entropy vanishes
identically:






Tr δ(w) ln(σL ⊗ σR ) = TrL TrR (δ(w)) ln σL + TrR TrL (δ(w)) ln σR = 0.

(13)

Combining quantum Pinsker’s inequality 12 ∥δ(w)∥21 ≤ D(σLR (w)∥σ0 ) on the left with the sand
e 2 (ρ∥σ) = ln Tr (σ −1/4 ρσ −1/4 )2 ≤ Tr(δσ −1/2 δσ −1/2 ) =:
wiched Rényi-2 bound D(ρ∥σ) ≤ D
χ2KMS (ρ∥σ) [15] on the right produces a universal quadratic scaling: both lower and upper
−2w/ξfull ) (whenever the leading eigenmode couples
bounds scale as ∥δ(w)∥2 = O(λ2w
max ) = O(e
non-trivially to the boundary state and E has no Jordan obstruction), forcing ξCMI = ξfull /2.

3.2

Exact d = 2, χ = 2 No-Even-Dominance Constraint and KMS χ2 Cancellation

To analyze Z2 parity sectors explicitly, consider a right-canonical χ = 2 MPS with Z2 virtual
symmetry Z = diag(1, −1): parity-even Kraus matrices are diagonal and parity-odd Kraus matrices
are off-diagonal. In the minimal physical spin-1/2 case (d = 2), A(+) = diag(a, b) and A(−) = d0 0c
with a2 + c2 = 1 and b2 + d2 = 1. The transfer channel E block-diagonalizes into the Z2 -even
subspace span{|0⟩⟨0|, |1⟩⟨1|} with eigenvalues {1, λe } and the Z2 -odd subspace span{|0⟩⟨1|, |1⟩⟨0|}
with eigenvalues {λ+ , λ− }:
λe = a2 − d2 ,

λ− = ab − cd.

λ+ = ab + cd,

(14)

Theorem 3.1 (General d = 2, χ = 2 MPS constraint and p-independent KMS χ2 cancellation).
Over any ordered field F of characteristic 0, let a2 + c2 = 1, b2 + d2 = 1, and c2 + d2 ̸= 0 (and for
part (iii), assume c ̸= 0 and d ̸= 0 so that p0 , p1 > 0 and σ0 is invertible).
(i) No-even-dominance constraint: The Z2 -even subleading eigenvalue factors identically as
1 − λ2+ = (ad − bc)2 .

λe = λ+ λ− ,

(15)

In particular, |λ+ |, |λ− | ≤ 1 forces |λe | ≤ max(|λ+ |, |λ− |): no d = 2, χ = 2 right-canonical
Z2 -symmetric MPS can be strictly even-dominated.
2

(ii) Exact X-state boundary matrix and marginal preservation: With left fixed point p0 = c2d+d2 ,
2

p1 = c2c+d2 (p0 + p1 = 1), the boundary state Eq. (10) has the exact X-state form




σLR (w) = 



p0 (p0 + p1 λw
e)

0

0

p0 p1 (1 − λw
e)
w
λw
√
+ −λ−
p0 p1 2

0

λw +λw
√
p0 p1 + 2 −

0

√

0

w
λw
+ −λ−
2
p0 p1 (1 − λw
e)

p0 p1

0

√

p0 p1

w
λw
+ +λ−
2


0

0




,



p1 (p1 + p0 λw
e)

satisfying Tr σLR (w) = 1 and TrL σLR (w) = TrR σLR (w) = diag(p0 , p1 ) for every w ∈ N.

6

(16)

(iii) Exact (p0 , p1 )-independent KMS χ2 -divergence: Writing δ(w) = σLR (w) − σ0 with σ0 =
diag(p20 , p0 p1 , p0 p1 , p21 ), all dependence on the non-uniform boundary spectrum (p0 , p1 ) cancels
identically for every w ∈ N:
χ2KMS σLR (w) ∥ σ0 =


3
X

p
r,s=0

|δrs (w)|2
2w
2w
= λ2w
e + λ+ + λ− .
(σ0 )rr (σ0 )ss

(17)

Proof. For (i), a2 − d2 = a2 (b2 + d2 ) − d2 (a2 + c2 ) = a2 b2 − c2 d2 = (ab + cd)(ab − cd), and
1 − (ab + cd)2 = (a2 + c2 )(b2 + d2 ) − (ab + cd)2 = (ad − bc)2 . For (ii)–(iii), direct expansion of
E w (|k⟩⟨l|) in the diagonal/off-diagonal eigenbases gives Eq. (16); substituting δ00 = δ33 = −δ11 =
√
√
w
w
−δ22 = p0 p1 λw
p0 p1 (λw
p0 p1 (λw
e and δ03 =
+ + λ− )/2, δ12 =
+ − λ− )/2 cancels all p0 , p1 factors
2
2w
2w
2w
identically into (p0 + p1 ) λe + λ+ + λ− . Machine-checked in Lean 4.36.0 (d2_chi2_even_eq_
odd_product, d2_chi2_cauchy_schwarz_gap, d2_chi2_left_fixed_point, boundary_xstate_
trace_and_marginals, general_xstate_kms_chi2_cancellation), and matched against exact
characteristic polynomials of direct 2w × 2w reduced density matrices ρB(w) (w = 1, 2, 3) at the
5
Pythagorean witness (a, c, b, d) = ( 45 , 53 , 12
13 , 13 ) in Suite 2.

3.3

Bell-Diagonal χ = 2 MPS Family and Three-Regime Parity Separation

Allowing d ≥ 3 physical states lifts the d = 2 constraint Eq. (15) and unlocks an exact closed-form
Bell-diagonal family with independent parity eigenvalues. Take Z2 -even Kraus operators {ur I2 }m
r=1
P
and vZ, and Z2 -odd Kraus operator tX, normalized by usq + v 2 + t2 = 1 (usq := r u2r > 0,
v 2 , t2 > 0). Then σL = σR = 21 I2 (Scut = ln 2), the transfer-matrix eigenvalues are
λe = 1 − 2t2 ,

λ+ = 1 − 2v 2 ,

λ− = 1 − 2v 2 − 2t2 ,

(18)

and the boundary state σLR (w) is diagonal in the four-state Bell basis {|Φ+ ⟩, |Φ− ⟩, |Ψ+ ⟩, |Ψ− ⟩}
with exact rational eigenvalues
w
w
1 + λw
e − λ+ − λ−
,
4
w
w
1 − λw
e − λ+ + λ−
µ3 (w) =
.
4

w
w
1 + λw
e + λ+ + λ−
,
4
w
w
1 − λw
e + λ+ − λ−
µ2 (w) =
,
4

µ0 (w) =

µ1 (w) =

(19)

Theorem 3.2 (Bell-diagonal exact spectrum, universal non-asymptotic sandwich, and parity
separation). For any Kraus weights usq , v 2 , t2 ≥ 0 summing to 1 and every w ∈ N:
(i) Stochastic recurrence and positivity: 3j=0 µj (w) = 1, and advancing w 7→ w + 1 acts as the
Pauli stochastic transition µ0 (w + 1) = usq µ0 (w) + v 2 µ1 (w) + t2 µ2 (w) (and its Klein-four
permutations), proving µj (w) ≥ 0 for all w ∈ N by induction.
P

(ii) Exact χ2 -divergence and Bell-parity projections: Since σLR (w) commutes with σ0 = 14 I4 ,
the semi-infinite CMI is the exact four-outcome classical relative entropy I(A : C | B(w)) =
P3
2
j=0 µj (w) ln(4µj (w)), its exact Pearson χ -divergence is
χ2 (µ(w) ∥ U4 ) := 4

3 
X

µj (w) −

j=0

1
4

2

2w
2w
= λ2w
e + λ+ + λ− ,

(20)

which satisfies Turán log-convexity χ2 (w)χ2 (w + 2) − χ2 (w + 1)2 ≥ 0, and the three signed
P (α)
Bell-parity contrasts satisfy j sj (µj (w)− 41 ) = λw
α (α ∈ {e, +, −}), implying ∥µ(w)−U4 ∥1 ≥
w
λmax .
(iii) Non-asymptotic universal quadratic sandwich: Combining Pinsker’s inequality 12 ∥µ(w) −
U4 ∥21 ≤ D(µ(w)∥U4 ) with the elementary bound ln(4µj ) ≤ 4µj − 1 =⇒ D(µ(w)∥U4 ) ≤
χ2 (µ(w)∥U4 ) yields, for every w ∈ N,
1 2w
2w
2w
2w
λ
≤ I(A : C | B(w)) ≤ λ2w
e + λ+ + λ− ≤ 3 λmax .
2 max
7

(21)

Table 2: Exact rational χ = 2 Z2 -symmetric MPS witnesses separating all three parity-sector
orderings of (ξfull , ξCMI , ξeven ), machine-checked in Lean 4.36.0 and Suite 2–3.
Witness
Regime

/

Rational
Params

λe

λ+

λ−

ξfull

ξCMI

ξeven & Ordering

31
49

41
49

23
49

5.610

2.805

2.184 (ξfull > ξCMI > ξeven )

49
81

7
9

31
81

3.979

1.990

1.990 (ξfull > ξCMI = ξeven )

7
9

1
9

− 91

3.979

1.990

3.979 (ξfull = ξeven > ξCMI )

0

24
25

0

24.497

12.248

0 (ξeven = 0, ξCMI > 12)

Regime A (Odd- (u, v, t)
=
dom.)
( 67 , 27 , 37 )
Regime B (TFIM usq = 56
81 , v =
4
1
coinc.)
,
t
=
3
9
Regime C (Even- (u, v, t)
=
dom.)
( 23 , 23 , 13 )
Zero-Even (d = 2)
(a, c, b, d)
=
( 45 , 35 , 35 , 45 )

(a) Exact Bell-Diagonal MPS CMI & Pinsker--χ2 Sandwich

(b) Three-Regime Separation of ξfull, ξCMI, and ξeven
ξfull
ξCMI = ξfull/2
ξeven

Decay length scale (lattice sites)

Semi-infinite CMI I(A : C ∣ B(w))

100

10−1

10−2

10−3

Regime A (odd-dom): λ + = 41/49, λe = 31/49
Regime B (TFIM coinc.): λ + = 7/9, λe = 49/81
Regime C (even-dom): λe = 7/9, λ + = 1/9

2

4

6

8

10

Collar width w

12

14

16

101

ξeven = 0

100
Regime A
(Odd-dom)

Regime B
(TFIM coinc.)

Regime C
(Even-dom)

Zero-Even
(4/5, 3/5)

Figure 1: (a) Exact semi-infinite CMI I(A : C | B(w)) (solid curves with markers) for Regimes A, B,
and C of the Bell-diagonal χ = 2 MPS family, tightly enclosed inside the provable non-asymptotic
2
Pinsker–χ2 sandwich [ 12 λ2w
max , χ (w)] (shaded bands, Eq. (21)). (b) Log-scale separation of ξfull ,
ξCMI = ξfull /2, and ξeven across all four exact rational witnesses of Table 2, demonstrating that
ξCMI = ξeven occurs only on the codimension-1 coincidence locus λe = λ2+ (Regime B, matching
the 1D TFIM double factor-of-2 cancellation).
Taking − w1 ln(·) proves limw→∞ − w1 ln I(A : C | B(w)) = −2 ln λmax = 2/ξfull , i.e., ξCMI =
ξfull /2.


(iv) Complete three-regime separation (Table 2): Exact rational witnesses realize all three orderings
among (ξfull , ξCMI , ξeven ), together with the d = 2 zero-even-sector counterexample (a, c, b, d) =
24
(ξCMI = 12.248).
( 54 , 35 , 53 , 45 ) where λe = 0 (ξeven = 0) while λ+ = 25
Proof. Parts (i)–(iv) are machine-checked in Lean 4.36.0 across bell_eigenvalues_sum_
one, bell_eigenvalues_stochastic_step, bell_eigenvalues_nonneg, bell_chi2_exact_
identity, bell_parity_projections, universal_quadratic_cmi_sandwich, bell_chi2_
turan_log_convex, and the four witness theorems witness_regimeA_odd_dominated through
witness_zero_even_sector_nonzero_cmi, and corroborated against direct 3w ×3w / 5×5 Kraus
density-matrix characteristic polynomials in Suite 3.

Resolution of Version 1’s factor-of-2 puzzle. Figure 1 and Table 2 resolve Version 1’s
central conceptual error completely. In the 1D TFIM (h > 1), the leading Z2 -odd correlation
decays as h−w (ξz = 1/ ln h), while the leading Z2 -even (two-fermion) correlation decays as h−2w
(ξeven = 1/(2 ln h) = ξz /2). Thus the 1D TFIM sits on the special coincidence locus λe = λ2+
8

(Regime B): the universal quadratic relative-entropy law halves ξz to ξCMI = ξz /2, and TeNPy’s Z2 parity-conserving correlation_length2() independently halves ξz to ξeven = ξz /2. Away from
this locus (Regimes A, C, and the zero-even counterexample), ξCMI and ξeven diverge arbitrarily.

4

Pillar 3: Pre-Asymptotic Estimator Bias and the Half-Shifted
Richardson Safe-Rate Estimator

In practice, I(A : C | B(w)) is rarely a pure single exponential at finite collar width w: in injective
MPS, subleading transfer-matrix eigenvalues produce multi-exponential mixtures; in integrable
spin chains such as the 1D TFIM, the two-fermion continuum introduces an algebraic prefactor
I(w) ∼ Cw−γ e−α∞ w (with γ = 12 in the 1D TFIM, Sec. 5). We now prove exact monotonicity
and bias theorems for the local effective-length estimator
r(w) := ln

I(w)
,
I(w + 1)

ξlocal (w) :=

−1
1
= ln I(w) − ln I(w + 1) ,
r(w)

(22)

noting that Eq. (22) repairs Version 1’s redundant indexing I(A : C|B(w))(w).
Theorem 4.1 (Multi-mode Turán log-convexity and strictly increasing ratio). Over any ordered
field F :
(i) For any two-mode mixture I2 (w) = c1 q1w + c2 q2w with c1 , c2 > 0 and 0 < q2 < q1 ,
I2 (w)I2 (w + 2) − I2 (w + 1)2 = c1 c2 q1w q2w (q1 − q2 )2 > 0,

(23)

so the discrete ratio R(w) := I2 (w + 1)/I2 (w) is strictly increasing (R(w) < R(w + 1))
and strictly bracketed in (q2 , q1 ) for every w ∈ N. Consequently, when q1 < 1, ξlocal (w) =
(− ln R(w))−1 increases strictly toward ξ∞ = (− ln q1 )−1 from below.
(ii) For any three-mode mixture I3 (w) =

P3

w
j=1 cj qj , the algebraic identity

I3 (w)I3 (w + 2) − I3 (w + 1)2 =

X

ci cj qiw qjw (qi − qj )2

(24)

1≤i<j≤3

holds over any field; whenever cj ≥ 0 and qj ≥ 0 for all j ∈ {1, 2, 3}, the right-hand side is
non-negative (≥ 0).
Proof. Direct algebraic expansion establishes Eqs. (23)–(24); dividing Eq. (23) by
I2 (w)I2 (w + 1) > 0 proves R(w + 1) − R(w) > 0. Machine-checked in Lean 4.36.0
(twoMode_turan_identity, twoMode_ratio_strictly_increasing, twoMode_ratio_bracket,
threeMode_turan_identity).
Theorem 4.2 (Power-law bias, naive A-CMI failure, and conservative half-shifted Richardson).
Consider a pure power-law-prefactored exponential profile I(w) = Cw−γ e−α∞ w (γ > 0, α∞ > 0),
so r(w) = α∞ + γΛ(w) with Λ(w) := ln(1 + 1/w).
(i) Overestimation and failure of naive OLS A-CMI bounds: Writing u := (2w + 1)−1 ∈ (0, 13 ],
P
2
u2k+1
the convergent positive-term series Λ(w) = 2 artanh(u) = 2 ∞
k=0 2k+1 gives Λ(w) > 2w+1 for
all w ≥ 1. Hence
2γ
r(w) > α∞ +
> α∞
(∀w ≥ 1),
(25)
2w + 1
so every finite-window log-linear OLS rate α̂[w1 ,w2 ] (a positive convex combination of
2γ
2 −1
{r(w)}w
w=w1 ) strictly exceeds α∞ by at least 2w2 −1 . Therefore any A-CMI certificate I(w) ≤
Ke−α̂w using α̂ fails for all sufficiently large w (specifically whenever (α̂ − α∞ )w − γ ln w >
ln(K/C)).

9

(ii) Half-shifted Richardson safe-rate estimator: Define
1
3
r(w + 1) − w +
r(w).
2
2




αsafe (w) := w +
2





(26)

4

Let g(w) := (w + 12 )Λ(w) = 1 + u3 + u5 + . . . , which satisfies the exact rational artanh bracket
glo (w) ≤ g(w) ≤ ghi (w) with
glo (w) := 1 +

1
,
3(2w + 1)2
2k

ghi (w) := glo (w) +

1
,
20w(w + 1)(2w + 1)2

(27)

4

u
u
1
obtained by bounding ∞
k=2 2k+1 < 5(1−u2 ) = 20w(w+1)(2w+1)2 . For every w ≥ 1, clearing the
positive denominator D(w) = 60(w + 1)(w + 2)(2w + 1)2 (2w + 3)2 yields the exact strictly
positive cubic

P

D(w) glo (w) − ghi (w + 1) = 160w3 + 628w2 + 788w + 317 > 0.


(28)

Hence g(w + 1) ≤ ghi (w + 1) < glo (w) ≤ g(w), proving that αsafe (w) is strictly conservative
(A-CMI-valid) for every w ≥ 1, with explicit O(w−3 ) accuracy:


0 < α∞ − αsafe (w) ≤ γ ghi (w) − glo (w + 1) =

γ
+ O(w−4 ).
6w3

(29)

Proof. Since (w + 32 ) − (w + 12 ) = 1, αsafe (w) = α∞ + γ[g(w + 1) − g(w)]. All algebraic
inequalities (Eqs. (25), (28), and (29)) are machine-checked over any ordered field of characteristic
0 in Lean 4.36.0 (naive_rate_overestimates_asymptotic, halfShiftedRichardson_exact_
decomposition,
artanh_bracket_strict_descent,
halfShiftedRichardson_strictly_
conservative, halfShiftedRichardson_cubic_error_bound) and corroborated for w = 1 . . . 20
in Suite 4.
Remark 4.3 (Subleading O(1/w) caveat in physical spin chains). Theorem 4.2(ii) guarantees
strict conservatism αsafe (w) < α∞ for pure profiles Cw−γ e−α∞ w . When an additional subleading
amplitude correction 1 + c1 /w is present (as in the 1D TFIM, where c1 < 0), r(w) acquires a
+c1 /w2 term and αsafe (w) = α∞ − c1 /w2 + O(w−3 ) can overshoot α∞ slightly at O(w−2 ) while
still eliminating the dominant O(1/w) bias completely—reducing the h = 1.5 rate error at w = 11
from 7.32% (OLS) to 0.0077% (Table 3).

5

Pillar 4: Exact Thermodynamic-Limit 1D TFIM Analysis and
Complete Version 1 Reconciliation

5.1

Exact Free-Fermion Toeplitz–CTM Formulation (L = ∞)

Via the Jordan–Wigner transformation, the paramagnetic ground state (h > 1) of Eq. (1) is
a Gaussian free-fermion state directly in the thermodynamic limit L = ∞—eliminating both
the wmax = 12 dense-matrix bottleneck (212 = 4096) of Version 1 and the L = 400 open-chain
boundary distortion of Version 1’s verification note.
1. Exact half-chain entropy Scut (h): By Baxter’s corner transfer matrix
(CTM) solution [17,
√
18, 19], for k := 1/h ∈ (0, 1) and complementary modulus k ′ = 1 − k 2 , the single-particle
entanglement energies are εj = (2j + 1)ε (j ≥ 0) with ε = πK(k ′ )/K(k), yielding
Scut (h) =

∞ 
X
(2j + 1)ε
j=0

1 + e(2j+1)ε

10

+ ln 1 + e

−(2j+1)ε 



.

(30)

2. Exact w-site block entropy S(B(w), h): The Majorana correlation matrix of B(w) is determined
by the w × w non-symmetric Toeplitz matrix (Tw )rs = gr−s (k) (0 ≤ r, s ≤ w − 1) generated
by the symbol f (z) = (1 − kz)1/2 (1 − kz −1 )−1/2 :

gn (k) =




(−1/2)n n

1 1
2

k
n
−
F
,
;
n
+
1;
k

2 1

2 2
n!

(n ≥ 0),




(1/2)|n| |n|


k 2 F1 |n| + 21 , − 12 ; |n| + 1; k 2


(n < 0).

|n|!

(31)

Denoting the singular values of Tw by ν1 , . . . , νw ∈ [0, 1] (square roots of eigenvalues of Tw⊤ Tw ),
P
1−νj 
the exact block entropy is S(B(w), h) = w
where H2 (p) = −p ln p−(1−p) ln(1−p).
j=1 H2
2

5.2

Exact Large-h Rational Perturbation for w = 1, 2 and Exact L = 2 Witness

Theorem 5.1 (Exact large-h TFIM Toeplitz perturbation for w = 1, 2). Let k = 1/h ∈ (0, 1).
Expanding Eq. (31) in exact rational powers of k yields
k 2 3k 4 5k 6
−
−
+ O(k 8 ),
4
64
256
k k3
3k 5
k 3k 3 5k 5
g1 (k) = − −
−
+ O(k 7 ),
g−1 (k) = −
−
+ O(k 7 ).
2 16 128
2
16
128

g0 (k) = 1 −

(32)

Consequently:
2

0
(i) For w = 1, ν1 = g0 (k) gives p1 = 1−g
= k8 + O(k 4 ), while the CTM nome qCTM = e−ε =
2
2
k
4
2
4
2
16 +O(k ) gives 2Scut (h) = 2H2 (k /16)+O(k ln k). The ln(k ) singularities cancel identically
between 2Scut and S(B(1)), yielding

ITFIM (1; h) = 2H2

k2
16

!

− H2

k2
8

(ii) For w = 2, the singular values ν± of T2 =

!

+ O(k 4 ln k) =

ln 2 −2
h + O(h−4 ln h).
8

(33)

g0 g−1 
satisfy the exact algebraic splitting identity
g1 g0

(ν+ − ν− )2 = Tr(T2⊤ T2 ) − 2 det(T2 ) = (g1 + g−1 )2 =
2

4

k6
+ O(k 8 ).
16

(34)

6

17k
8
Moreover, the mean block occupation p̄2 := 2−(ν+4+ν− ) = k16 + 7k
256 + 2048 + O(k ) matches the
2
4
6
qCTM
69k
8
4
leading CTM occupation pCTM := 1+qCTM = k16 + 7k
256 + 4096 + O(k ) identically through O(k )
35 6
(with exact mismatch p̄2 − pCTM = − 4096 k + O(k 8 ) verified in Suite 5), while the half-splitting
3
−
is ∆2 = ν+ −ν
= k16 + O(k 5 ). Expanding 2H2 (pCTM ) − [H2 (p̄2 + ∆2 ) + H2 (p̄2 − ∆2 )] =
4
∆22 /[pCTM (1 − pCTM )] + O(k 6 ln k) (where the O(k 6 ) mismatch and j ≥ 1 CTM modes enter
at O(k 6 ln k)) gives

ITFIM (2; h) =

(k 3 /16)2
1 −4
+ O(k 6 ln k) =
h + O(h−6 ln h).
2
k /16
16

(35)

Proof. The exact rational series Eq. (32) and splitting identity Eq. (34) are verified in Lean 4.36.0
(tfim_large_h_toeplitz_w1_w2_algebra) and Suite 5; numerical cross-check at h = 200 yields
1
I(1; 200) · 2002 = 0.086654 vs. ln82 = 0.086643 and I(2; 200) · 2004 = 0.062507 vs. 16
= 0.062500.
In addition, Suite 6 verifies an exact rational√finite-chain (L = 2) paramagnetic TFIM witness at
the Pythagorean field h = 65 , where E0 = − 1 + 4h2 = − 13
5 , the ground state is strictly Z2 -even
(X1 X2 |ψ0 ⟩ = +|ψ0 ⟩), and the single-site reduced density matrix has exact rational spectrum
1 25
{ 26
, 26 }.

11

Table 3: Exact thermodynamic-limit (L = ∞, 50-digit precision) 1D TFIM paramagnetic phase
scan, comparing exact scales ξz = 1/ ln h and ξCMI = ξeven = 1/(2 ln h) against Version 1’s [6, 11]
OLS estimator and our half-shifted Richardson estimator αsafe (11) (Eq. (26)).
h
3.000
2.000
1.500
1.200
1.050
1.005

Scut

ξz

ξCMI = ξeven

ξOLS [6, 11]

0.043230
0.088843
0.153491
0.253355
0.400141
0.611046

0.9102
1.4427
2.4663
5.4848
20.496
200.50

0.4551
0.7213
1.2332
2.7424
10.248
100.25

0.4432
0.6919
1.1491
2.3496
6.4122
20.485

2 ln h α̂OLS [6, 11]
2.19722
1.38629
0.81093
0.36464
0.09758
0.00998

2.25633
1.44530
0.87027
0.42560
0.15595
0.04882

αsafe (11)

Err: OLS → αsafe

2.19770
1.38680
0.81087
0.36293
0.10038
0.01598

2.69% → 0.022%
4.26% → 0.037%
7.32% → 0.0077%
16.7% → 0.47%
59.8% → 2.87%
389% → 60.2%

Table 4: Self-contained exact thermodynamic-limit (L = ∞) reference table of I(A : C | B(w))
and ξlocal (w) for w = 1 . . . 12 at h = 1.5 and h = 1.005, replacing Version 1’s unlinked JSONL files.

5.3

w

Ih=1.5 (w)

ξlocal, h=1.5 (w)

Ih=1.005 (w)

ξlocal, h=1.005 (w)

1
2
3
4
5
6
7
8
9
10
11
12

7.635495 × 10−2
2.377557 × 10−2
8.726952 × 10−3
3.376807 × 10−3
1.345846 × 10−3
5.468112 × 10−4
2.252248 × 10−4
9.372023 × 10−5
3.930718 × 10−5
1.658854 × 10−5
7.035804 × 10−6
2.996388 × 10−6

0.85709
0.99776
1.05320
1.08707
1.11028
1.12739
1.14053
1.15087
1.15916
1.16591
1.17150
1.17621

7.558455 × 10−1
6.367211 × 10−1
5.690571 × 10−1
5.213262 × 10−1
4.844445 × 10−1
4.544210 × 10−1
4.291336 × 10−1
4.073166 × 10−1
3.881536 × 10−1
3.710870 × 10−1
3.557189 × 10−1
3.417552 × 10−1

5.8307
8.9007
11.4149
13.6290
15.6302
17.4655
19.1653
20.7514
22.2397
23.6430
24.9712
26.2325

50-Digit Thermodynamic-Limit Phase Scan and Complete Version 1 Audit

Evaluating Eqs. (30)–(31) at 50-digit arbitrary precision (scripts/generate_figures.py) yields
the complete paramagnetic phase scan in Table 3, the complete self-contained w = 1 . . . 12 reference
values in Table 4, and Figure 2.
Large-w evaluation up to w = 40 confirms the exact algebraic prefactor exponent γ = 12 : at
h = 2.0, the effective exponent γeff (w) := [r(w) − 2 ln h]/ ln(1 + 1/w) rises smoothly from 0.4910
√
(w = 10) to 0.4975 (w = 40) while I(w) w h2w → 0.1394; at h = 1.5, γeff (w) rises from 0.4907
√
(w = 10) to 0.4961 (w = 40) while I(w) w h2w → 0.1767.

6

Conclusions and Verification Summary

This Version 2 upgrade transforms ARR-2026-7X027P5YTZ9M88CK from a two-point numerical note
into a self-contained, machine-checked theory of semi-infinite conditional mutual information in 1D
pure quantum spin chains. The universal quadratic decay law ξCMI = ξfull /2 (Theorem 3.1–3.2),
the complete three-regime separation of (ξfull , ξCMI , ξeven ), the conservative O(w−3 ) half-shifted
Richardson estimator αsafe (w) (Theorem 4.2), and the exact L = ∞ free-fermion Toeplitz–CTM
benchmark (Tables 3–5) resolve every theoretical, numerical, and reproducibility objection raised
against Version 1. All 38 Lean 4.36.0 theorems, 6 zero-float SymPy suites (7/7 pytest -W error),
and the 50-digit benchmark and figure scripts are publicly archived under the MIT license at
https://github.com/lluiseriksson/semi-infinite-cmi-tfim-mps-v2 (release tag v1.0.1).

12

(a) Exact L = ∞ TFIM CMI Scan

(c) Near-Critical h = 1.005 (w ≪ ξCMI)

(b) Gapped h = 1.5: Drift vs. Richardson

100

10−8
10−10

1.1

1.0

ff

10−12

1.2

Naive ξlocal(w)

10−14
10−16

h = 3.0

h = 1.2

h = 2.0

h = 1.05

h = 1.5

80

Exact L = ∞ ξlocal(w)

60

Exact ξCMI = ξeven = 100.25
v1 TeNPy ξcorr = 87.774
v1 fit window [6, 11]

40

ff

10−6

E ective length (sites)

10−4

E ective length (sites)

ITFIM(A : C ∣ B(w)) (L = ∞)

100

1.3

10−2

Half-shifted Rich. αsafe(w)−1

0.9

20

Exact ξCMI = (2ln 1.5)−1 = 1.233
v1 TeNPy ξcorr = 1.120

h = 1.005

0
2

4

6

8

10

12

14

16

5

Collar width w

10

15

Collar width w

20

25

5

10

15

20

25

Collar width w

Figure 2: (a) Exact L = ∞ 1D TFIM semi-infinite CMI across the six paramagnetic couplings
of Table 3. (b) Dedicated y-axis for gapped h = 1.5 (w ≤ 27), revealing the continued algebraic
drift of ξlocal (w) toward ξCMI = 1.2332 (hidden in Version 1’s shared-axis plot) and the rapid
convergence of half-shifted Richardson αsafe (w)−1 (0.0077% error at w = 11). (c) Dedicated
y-axis for near-critical h = 1.005 (w ≤ 29), contrasting the pre-asymptotic growth of ξlocal (w)
(5.83 → 41.48) against both the exact ξCMI = ξeven = 100.25 and Version 1’s finite-χ truncated
TeNPy value 87.774.

A

Verbatim Core Lean 4.36.0 Declarations and 38-Theorem Audit
Map

Both
Lean
4.36.0
modules
(lean/SemiInfiniteCMICore.lean
and
lean/MPSParitySeparation.lean) import strictly Init.Grind.Ring and Init.Grind.Ordered
(zero Mathlib) and compile cleanly under lean -DwarningAsError=true with zero sorry, zero
warnings, zero native_decide, and axioms strictly within [propext, Classical.choice,
Quot.sound] as verified by lean/AuditAxioms.lean. Listing 1 gives verbatim excerpts including
complete file-level typeclass headers.
Listing 1: Verbatim Lean 4.36.0 core definitions and representative theorem signatures with full
typeclass headers.
import Init.Grind.Ring
import Init.Grind.Ordered
namespace SemiInfiniteCMI
open Lean.Grind
def fpow {F : Type} [Field F] (x : F) : Nat -> F
| 0 => 1 | n + 1 => fpow x n * x
def cmi {F : Type} [Field F] (sAB sBC sB sABC : F) : F := sAB + sBC - sB - sABC
def halfShiftedRichardson {F : Type} [Field F] (w rW rW1 : F) : F :=
(w + (3 : F) / (2 : F)) * rW1 - (w + (1 : F) / (2 : F)) * rW
def bellChi2 {F : Type} [Field F] (le lp lm : F) (w : Nat) : F :=
(4 : F) * ((bellMu0 le lp lm w - (1 : F) / (4 : F)) * (bellMu0 le lp lm w - (1 : F) / (4 : F))) +
(4 : F) * ((bellMu1 le lp lm w - (1 : F) / (4 : F)) * (bellMu1 le lp lm w - (1 : F) / (4 : F))) +
(4 : F) * ((bellMu2 le lp lm w - (1 : F) / (4 : F)) * (bellMu2 le lp lm w - (1 : F) / (4 : F))) +
(4 : F) * ((bellMu3 le lp lm w - (1 : F) / (4 : F)) * (bellMu3 le lp lm w - (1 : F) / (4 : F)))
theorem artanh_bracket_strict_descent
{F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
(w : F) (hw : (1 : F) <= w) : gUpper (w + (1 : F)) < gLower w
theorem universal_quadratic_cmi_sandwich
{F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
[IsCharP F 0] (le lp lm lamMax cmiVal : F) (w : Nat)
(he : le * le <= lamMax * lamMax) (hp : lp * lp <= lamMax * lamMax)
(hm : lm * lm <= lamMax * lamMax)
(hPinsker : (1 : F) / (2 : F) * fpow (lamMax * lamMax) w <= cmiVal)
(hChi2 : cmiVal <= bellChi2 le lp lm w) :
(1 : F) / (2 : F) * fpow (lamMax * lamMax) w <= cmiVal /\
cmiVal <= (3 : F) * fpow (lamMax * lamMax) w

13

Table 5: Point-by-point audit reconciling every Version 1 Table 1 datum and every substantive
finding from the prior Version 1 assessments against the exact L = ∞ benchmark and Theorems 2.1–
5.1.
Observable / Is- Version
sue
Value

1

h
=
1.5: 1.149
(early)
ξrec [6, 11]
([1.149, 1.158])

TeNPy
h = 1.5: ξcorr

Diagnosis & Resolution in Version 2

Confirmed to 5 digits (w ≤ 12 iMPS was
converged); however α̂ = 0.8703 > 2 ln 1.5 =
0.8109 fails as an asymptotic A-CMI bound
(Theorem 4.2).
ξz
=
2.4663, Reflects Z2 -even sector halving (ξeven = ξz /2)
ξeven = 1.2332
plus 9.18% finite-χ suppression (1.120 vs.
(early)
1.2332); coincidence with ξrec
explained
by Theorem 3.2.
20.4846
Confirmed to 5 digits! Shows v1’s χeff = 110
([20.485, 22.017])
CMI values were accurate for w ≤ 12, whereas
v1’s L = 400 open-chain check (24.2 vs. exact
24.971 at w = 11) had 3.1% finite-size error.
ξz
=
200.50, Reflects Z2 -even sector halving (ξeven = ξz /2)
ξeven = 100.25
plus 12.44% finite-χ downward bias (87.774
vs. 100.25).
Exact bias ∆ = Proved in Theorem 2.1: odd w cancels auS1 − S0
tomatically; even w requires shift-averaging
S(B(w)).
1.14907
([1.149, 1.158])

1.120 (χeff = 13)

h
=
1.005: 20.485
(early)
ξrec [6, 11]
([20.485, 22.017])

h
=
TeNPy
ξcorr

Exact L = ∞
Value

1.005:

87.774 (χeff
110)

=

Unit-cell averaging

Unspecified
S(B)

for

References
[1] Omar Fawzi and Renato Renner. Quantum conditional mutual information and approximate
Markov chains. Communications in Mathematical Physics, 340(2):575–611, 2015.
[2] Fernando G. S. L. Brandão, Aram W. Harrow, Jonathan Oppenheim, and Sergii Strelchuk.
Quantum conditional mutual information, reconstructed states, and state redistribution.
Physical Review Letters, 115(5):050501, 2015.
[3] David Sutter, Omar Fawzi, and Renato Renner. Universal recovery map for approximate
Markov chains. Proceedings of the Royal Society A, 472(2186):20150623, 2016.
[4] David Sutter, Mario Berta, and Marco Tomamichel. Multivariate trace inequalities. Communications in Mathematical Physics, 352(1):37–58, 2017.
[5] Fernando G. S. L. Brandão and Michał Horodecki. Exponential decay of correlations implies
area law. Communications in Mathematical Physics, 333(2):761–798, 2015.
[6] Kohtaro Kato and Fernando G. S. L. Brandão. Quantum approximate Markov chains are
thermal. Communications in Mathematical Physics, 370(1):117–149, 2019.
[7] Lluis Eriksson. Typed pipeline for recoverability-rate-power links: A contract paper with a
closed recoverability lane and falsification criteria, 2026. AIRR.SCIENCE record ARR-20264G5E4HG7NM8YGB7S, https://airr.science/papers/ARR-2026-4G5E4HG7NM8YGB7S/.
[8] Lluis Eriksson. Emergent information distance from Petz recovery: Exact quantum-classical
recovery bounds, metric obstructions, fixed-target collar geometry, and thermal-field scaling,
2026. AIRR.SCIENCE record ARR-2026-4303A7YGN9957T0V, https://airr.science/
papers/ARR-2026-4303A7YGN9957T0V/.
14

Table 6: Complete 38-theorem Lean 4.36.0 audit inventory verified by lean/AuditAxioms.lean
(all strictly within [propext, Classical.choice, Quot.sound]).
#

Lean Declaration

Paper Ref.

Mathematical Content

1
2
3
4
5
6
7
8
9
10
11
12
13
14
15
16
17
18

semi_infinite_pure_cmi_identity
two_site_odd_width_exact_cancellation
two_site_even_width_unaveraged_bias
two_site_even_width_averaged_exact
cmi_step_eq_marginal
cmi_antitone_of_monotone_block_entropy
cmi_discrete_convex_of_ssa
cmi_telescoping_sum
symmetric_cat_state_cmi_obstruction
ghz_exact_cmi_floor
acmi_fidelity_threshold_bridge
twoMode_pos
twoMode_turan_identity
twoMode_ratio_strictly_increasing
twoMode_ratio_bracket
threeMode_turan_identity
naive_rate_overestimates_asymptotic
halfShiftedRichardson_exact_
decomposition
artanh_bracket_strict_descent
halfShiftedRichardson_strictly_
conservative
halfShiftedRichardson_cubic_error_
bound
d2_chi2_even_eq_odd_product
d2_chi2_cauchy_schwarz_gap
d2_chi2_left_fixed_point
boundary_xstate_trace_and_marginals
general_xstate_kms_chi2_cancellation
bell_eigenvalues_sum_one
bell_eigenvalues_stochastic_step
bell_eigenvalues_nonneg
bell_chi2_exact_identity
bell_parity_projections
universal_quadratic_cmi_sandwich
bell_chi2_turan_log_convex
witness_regimeA_odd_dominated
witness_regimeB_tfim_coincidence
witness_regimeC_even_dominated
witness_zero_even_sector_nonzero_cmi
tfim_large_h_toeplitz_w1_w2_algebra

Thm. 2.1(i)
Thm. 2.1(ii)
Thm. 2.1(iii)
Thm. 2.1(iii)
Prop. 2.3
Prop. 2.3
Prop. 2.3
Prop. 2.3
Prop. 2.4(i)
Prop. 2.4(i)
Prop. 2.4(ii)
Thm. 4.1(i)
Thm. 4.1(i)
Thm. 4.1(i)
Thm. 4.1(i)
Thm. 4.1(ii)
Thm. 4.2(i)
Thm. 4.2(ii)

I(A : C|B) = 2Scut −S(B) for pure 1-site TI states.
Odd-w automatic cancellation 2S̄ − S (0) (w).
Even-w unaveraged systematic bias S1 − S0 .
Bias cancellation under two-shift averaging.
One-step descent I(w) − I(w + 1) = δ(w).
Monotone S(B(w)) =⇒ I(w + 1) ≤ I(w).
SSA concavity =⇒ ∆2 I(w) ≥ 0.
P
Telescoping I(w) = I(w + n) +
δ(w + k).
k<n
Cat-state offset adds +ℓ to I(w).
GHZ exact non-decay witness IGHZ = ln 2 > 0.
Algebraic Fawzi–Renner / A-CMI threshold bridge.
Strict positivity of positive two-mode mixture.
I2 (w)I2 (w + 2) − I2 (w + 1)2 = c1 c2 q1w q2w (q1 − q2 )2 .
Strict monotonicity R(w) < R(w + 1).
Exact ratio bracket q2 < R(w) < q1 .
Three-mode pairwise-squares Turán identity.
r(w) > α∞ + 2γ/(2w + 1) for all w ≥ 1.
Exact weight-1 preservation of α∞ by αsafe .

Thm. 4.2(ii)
Thm. 4.2(ii)

Pure cubic proof ghi (w + 1) < glo (w) (w ≥ 1).
Strict A-CMI conservatism αsafe (w) < α∞ (w ≥
1).
Explicit O(w−3 ) accuracy cap on α∞ − αsafe (w).

19
20
21
22
23
24
25
26
27
28
29
30
31
32
33
34
35
36
37
38

Thm. 4.2(ii)
Thm. 3.1(i)
Thm. 3.1(i)
Thm. 3.1(ii)
Thm. 3.1(ii)
Thm. 3.1(iii)
Thm. 3.2(i)
Thm. 3.2(i)
Thm. 3.2(i)
Thm. 3.2(ii)
Thm. 3.2(ii)
Thm. 3.2(iii)
Thm. 3.2(ii)
Thm. 3.2(iv)
Thm. 3.2(iv)
Thm. 3.2(iv)
Thm. 3.2(iv)
Thm. 5.1

15

Exact d = 2, χ = 2 constraint λe = λ+ λ− .
Exact injectivity gap 1 − λ2+ = (ad − bc)2 .
Exact left fixed point (p0 , p1 ) of transfer matrix.
Unit trace and exact marginals σL , σP
R of M (w).
Exact (p0 , p1 )-independent χ2KMS =
λ2w
α .
P3
Normalization
µ (w) = 1 for all w.
j=0 j
Exact Pauli stochastic transition w 7→ w + 1.
Inductive non-negativity µj (w) ≥ 0 for all w.
2w
2w
Exact χ2 (µ(w)∥U4 ) = λ2w
e + λ+ + λ− .
w
w
Signed Bell-parity contrasts equal λe , λw
+ , λ− .
2w .
Non-asymptotic sandwich 21 λ2w
≤
I
≤
3λ
max
max
Turán log-convexity of χ2 (µ(w)∥U4 ).
2
Regime A rational witness: λe < λ+ < λ+ .
Regime B rational witness: λe = λ2+ .
Regime C rational witness: λ2+ < λ2e < λe .
Zero-even counterexample: λe = 0, λ+ = 24/25.
Exact g0 , g±1 (k) & w = 2 splitting (g1 + g−1 )2 =
k6 /16.

[9] Lluis Eriksson. Finite-size scaling of Petz recovery length in the TFIM: Threshold-dependent
operational exponents from exact diagonalization, 2026. AIRR.SCIENCE record ARR-20260MHWPSFFX696C8KW, https://airr.science/papers/ARR-2026-0MHWPSFFX696C8KW/.
[10] Lluis Eriksson. Operational signatures of criticality from Petz recovery: Collar-length
requirements in TFIM exact diagonalization, 2026. AIRR.SCIENCE record ARR-20262VT5B14BC88EG9TD, https://airr.science/papers/ARR-2026-2VT5B14BC88EG9TD/.
[11] Lluis Eriksson. CMI-based recoverability versus Wilson-loop diagnostics in Z2 lattice
gauge theory (2+1d): Exact diagonalization benchmark on small open lattices, 2026.
AIRR.SCIENCE record ARR-2026-6XR3EE53GH8E49RH, https://airr.science/papers/
ARR-2026-6XR3EE53GH8E49RH/.
[12] Lluis Eriksson. Clustering, recovery, and locality in algebraic quantum field theory: Quantitative bounds via split inclusions and modular theory, 2025. AIRR.SCIENCE record ARR-20257GXFT1VQV98JNA6Q, https://airr.science/papers/ARR-2025-7GXFT1VQV98JNA6Q/.
[13] Lluis Eriksson.
Split-regularized recoverability in type III AQFT: Conditional
expectations, split-dependent CMI, and an audit-friendly recoverability contract,
2026. AIRR.SCIENCE record ARR-2026-3QBZE3EYPV8Y6RPX, https://airr.science/
papers/ARR-2026-3QBZE3EYPV8Y6RPX/.
[14] Elliott H. Lieb and Mary Beth Ruskai. Proof of the strong subadditivity of quantummechanical entropy. Journal of Mathematical Physics, 14(12):1938–1941, 1973.
[15] Kristan Temme, Michael J. Kastoryano, Mary Beth Ruskai, Michael M. Wolf, and Frank
Verstraete. The χ2 -divergence and mixing times of quantum Markov processes. Journal of
Mathematical Physics, 51(12):122201, 2010.
[16] David Pérez-García, Frank Verstraete, Michael M. Wolf, and J. Ignacio Cirac. Matrix product
state representations. Quantum Information and Computation, 7(5–6):401–430, 2007.
[17] Ingo Peschel, Matthias Kaulke, and Örs Legeza. Density-matrix spectra for integrable models.
Annalen der Physik, 511(2):153–164, 1999.
[18] Pasquale Calabrese and John Cardy. Entanglement entropy and quantum field theory. Journal
of Statistical Mechanics: Theory and Experiment, 2004(06):P06002, 2004.
[19] A. R. Its, B.-Q. Jin, and V. E. Korepin. Entanglement in the XY spin chain. Journal of
Physics A: Mathematical and General, 38(13):2975–2990, 2005.

16


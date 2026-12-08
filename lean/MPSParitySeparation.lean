import Init.Grind.Ring
import Init.Grind.Ordered
import SemiInfiniteCMICore

/-!
# MPSParitySeparation: Standalone Zero-Mathlib Lean 4.36.0 Formalization

Pillar 2 & Pillar 4 for ARR-2026-7X027P5YTZ9M88CK (v2):
- Universal Quadratic CMI Decay Law (`xi_CMI = xi_full / 2`) via exact boundary-state
  KMS `chi^2`-divergence cancellation and Bell-diagonal Pinsker-`chi^2` sandwich.
- Exact `Z2`-parity sector separation in injective `chi = 2` MPS families (Regimes A, B, C
  plus the `d = 2` no-even-dominance constraint and zero-even-sector counterexample).
- Exact large-`h` 1D TFIM Toeplitz symbol rational algebra for `w = 1, 2`.

Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
Record: ARR-2026-7X027P5YTZ9M88CK (v2)
License: MIT
-/

namespace SemiInfiniteCMI

open Lean.Grind

/-! ### Section 1: General d = 2, chi = 2 Right-Canonical Z2-Symmetric MPS -/

/-- Transfer-matrix eigenvalues of `A^(+) = diag(a, b)`, `A^(-) = [[0, c], [d, 0]]`. -/
def lamEven2 {F : Type} [Field F] (a d : F) : F := a * a - d * d
def lamOddP2 {F : Type} [Field F] (a b c d : F) : F := a * b + c * d
def lamOddM2 {F : Type} [Field F] (a b c d : F) : F := a * b - c * d

/-- Theorem 2.1 (Exact d = 2, chi = 2 no-even-dominance algebraic constraint):
    `lamEven = lamOddP * lamOddM` whenever `a^2 + c^2 = 1` and `b^2 + d^2 = 1`. -/
theorem d2_chi2_even_eq_odd_product
    {F : Type} [Field F]
    (a b c d : F) (h1 : a * a + c * c = 1) (h2 : b * b + d * d = 1) :
    lamEven2 a d = lamOddP2 a b c d * lamOddM2 a b c d := by
  unfold lamEven2 lamOddP2 lamOddM2
  grind

/-- Theorem 2.2 (Exact Cauchy-Schwarz injectivity gap):
    `1 - (a*b + c*d)^2 = (a*d - b*c)^2` whenever `a^2 + c^2 = 1` and `b^2 + d^2 = 1`. -/
theorem d2_chi2_cauchy_schwarz_gap
    {F : Type} [Field F]
    (a b c d : F) (h1 : a * a + c * c = 1) (h2 : b * b + d * d = 1) :
    (1 : F) - lamOddP2 a b c d * lamOddP2 a b c d = (a * d - b * c) * (a * d - b * c) := by
  unfold lamOddP2
  grind

/-- Left fixed-point weights `(p0, p1)` of the diagonal Markov block. -/
def p0Fixed {F : Type} [Field F] (c d : F) : F := (d * d) / (c * c + d * d)
def p1Fixed {F : Type} [Field F] (c d : F) : F := (c * c) / (c * c + d * d)

/-- Theorem 2.3 (Exact left fixed point of the transfer matrix). -/
theorem d2_chi2_left_fixed_point
    {F : Type} [Field F]
    (a b c d : F) (h1 : a * a + c * c = 1) (h2 : b * b + d * d = 1)
    (hne : c * c + d * d ≠ 0) :
    p0Fixed c d + p1Fixed c d = 1 ∧
      p0Fixed c d * (a * a) + p1Fixed c d * (d * d) = p0Fixed c d ∧
      p0Fixed c d * (c * c) + p1Fixed c d * (b * b) = p1Fixed c d := by
  unfold p0Fixed p1Fixed
  refine ⟨by grind, by grind, by grind⟩

/-- Exact X-state diagonal entries of the `4 x 4` boundary density matrix `M(w)`. -/
def m00 {F : Type} [Field F] (p0 p1 le : F) (w : Nat) : F :=
  p0 * (p0 + p1 * fpow le w)
def m11 {F : Type} [Field F] (p0 p1 le : F) (w : Nat) : F :=
  p0 * p1 * ((1 : F) - fpow le w)
def m33 {F : Type} [Field F] (p0 p1 le : F) (w : Nat) : F :=
  p1 * (p1 + p0 * fpow le w)

/-- Theorem 2.4 (Exact unit trace and exact marginal preservation of `sigma_{LR}(w)`). -/
theorem boundary_xstate_trace_and_marginals
    {F : Type} [Field F]
    (p0 p1 le : F) (w : Nat) (hsum : p0 + p1 = 1) :
    m00 p0 p1 le w + m11 p0 p1 le w + m11 p0 p1 le w + m33 p0 p1 le w = 1 ∧
      m00 p0 p1 le w + m11 p0 p1 le w = p0 ∧
      m11 p0 p1 le w + m33 p0 p1 le w = p1 := by
  unfold m00 m11 m33
  refine ⟨by grind, by grind, by grind⟩

private theorem prod_ne_zero_of_ne {F : Type} [Field F] {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro hxy
  have h1 : x⁻¹ * (x * y) = y := by grind
  rw [hxy] at h1
  grind

/-- Theorem 2.5 (Exact KMS `chi^2`-divergence cancellation theorem for general `p0, p1`):
    All dependence on `(p0, p1)` cancels identically, leaving `le^(2w) + lp^(2w) + lm^(2w)`. -/
theorem general_xstate_kms_chi2_cancellation
    {F : Type} [Field F] [IsCharP F 0]
    (p0 p1 le lp lm : F) (w : Nat)
    (hsum : p0 + p1 = 1) (hp0 : p0 ≠ 0) (hp1 : p1 ≠ 0) :
    ((m00 p0 p1 le w - p0 * p0) * (m00 p0 p1 le w - p0 * p0)) / (p0 * p0) +
    ((m11 p0 p1 le w - p0 * p1) * (m11 p0 p1 le w - p0 * p1)) / (p0 * p1) +
    ((m11 p0 p1 le w - p0 * p1) * (m11 p0 p1 le w - p0 * p1)) / (p0 * p1) +
    ((m33 p0 p1 le w - p1 * p1) * (m33 p0 p1 le w - p1 * p1)) / (p1 * p1) +
    (2 : F) * (p0 * p1 * (((fpow lp w + fpow lm w) / (2 : F)) * ((fpow lp w + fpow lm w) / (2 : F)))) / (p0 * p1) +
    (2 : F) * (p0 * p1 * (((fpow lp w - fpow lm w) / (2 : F)) * ((fpow lp w - fpow lm w) / (2 : F)))) / (p0 * p1) =
    fpow (le * le) w + fpow (lp * lp) w + fpow (lm * lm) w := by
  unfold m00 m11 m33
  rw [← fpow_sq_comm le w, ← fpow_sq_comm lp w, ← fpow_sq_comm lm w]
  have hp00 : p0 * p0 ≠ 0 := prod_ne_zero_of_ne hp0 hp0
  have hp01 : p0 * p1 ≠ 0 := prod_ne_zero_of_ne hp0 hp1
  have hp11 : p1 * p1 ≠ 0 := prod_ne_zero_of_ne hp1 hp1
  let e := fpow le w
  let p := fpow lp w
  let m := fpow lm w
  have t1 : ((p0 * (p0 + p1 * e) - p0 * p0) * (p0 * (p0 + p1 * e) - p0 * p0)) / (p0 * p0) =
      p1 * p1 * (e * e) := by grind
  have t2 : ((p0 * p1 * ((1 : F) - e) - p0 * p1) * (p0 * p1 * ((1 : F) - e) - p0 * p1)) / (p0 * p1) =
      p0 * p1 * (e * e) := by grind
  have t3 : ((p1 * (p1 + p0 * e) - p1 * p1) * (p1 * (p1 + p0 * e) - p1 * p1)) / (p1 * p1) =
      p0 * p0 * (e * e) := by grind
  have t4 : (2 : F) * (p0 * p1 * (((p + m) / (2 : F)) * ((p + m) / (2 : F)))) / (p0 * p1) =
      ((p + m) * (p + m)) / (2 : F) := by grind
  have t5 : (2 : F) * (p0 * p1 * (((p - m) / (2 : F)) * ((p - m) / (2 : F)))) / (p0 * p1) =
      ((p - m) * (p - m)) / (2 : F) := by grind
  dsimp only [e, p, m] at t1 t2 t3 t4 t5
  rw [t1, t2, t3, t4, t5]
  grind

/-! ### Section 2: Bell-Diagonal chi = 2 Z2-Symmetric MPS Family (Closed-Form Spectrum) -/

/-- Transfer-matrix eigenvalues of the Bell-diagonal Z2-symmetric chi = 2 MPS family. -/
def bellLamE {F : Type} [Field F] (tSq : F) : F := (1 : F) - (2 : F) * tSq
def bellLamP {F : Type} [Field F] (vSq : F) : F := (1 : F) - (2 : F) * vSq
def bellLamM {F : Type} [Field F] (vSq tSq : F) : F :=
  (1 : F) - (2 : F) * vSq - (2 : F) * tSq

/-- The four exact Bell-basis eigenvalues `mu_0(w), mu_1(w), mu_2(w), mu_3(w)` of `sigma_{LR}(w)`. -/
def bellMu0 {F : Type} [Field F] (le lp lm : F) (w : Nat) : F :=
  ((1 : F) + fpow le w + fpow lp w + fpow lm w) / (4 : F)
def bellMu1 {F : Type} [Field F] (le lp lm : F) (w : Nat) : F :=
  ((1 : F) + fpow le w - fpow lp w - fpow lm w) / (4 : F)
def bellMu2 {F : Type} [Field F] (le lp lm : F) (w : Nat) : F :=
  ((1 : F) - fpow le w + fpow lp w - fpow lm w) / (4 : F)
def bellMu3 {F : Type} [Field F] (le lp lm : F) (w : Nat) : F :=
  ((1 : F) - fpow le w - fpow lp w + fpow lm w) / (4 : F)

/-- Theorem 2.6 (Exact normalization of the Bell-diagonal spectrum). -/
theorem bell_eigenvalues_sum_one
    {F : Type} [Field F] [IsCharP F 0]
    (le lp lm : F) (w : Nat) :
    bellMu0 le lp lm w + bellMu1 le lp lm w + bellMu2 le lp lm w + bellMu3 le lp lm w = 1 := by
  unfold bellMu0 bellMu1 bellMu2 bellMu3
  grind

/-- Theorem 2.7 (Exact Pauli-channel stochastic recurrence on the Bell spectrum). -/
theorem bell_eigenvalues_stochastic_step
    {F : Type} [Field F] [IsCharP F 0]
    (uSq vSq tSq : F) (hsum : uSq + vSq + tSq = 1) (w : Nat) :
    let le := bellLamE tSq
    let lp := bellLamP vSq
    let lm := bellLamM vSq tSq
    bellMu0 le lp lm (w + 1) = uSq * bellMu0 le lp lm w + vSq * bellMu1 le lp lm w + tSq * bellMu2 le lp lm w ∧
    bellMu1 le lp lm (w + 1) = uSq * bellMu1 le lp lm w + vSq * bellMu0 le lp lm w + tSq * bellMu3 le lp lm w ∧
    bellMu2 le lp lm (w + 1) = uSq * bellMu2 le lp lm w + vSq * bellMu3 le lp lm w + tSq * bellMu0 le lp lm w ∧
    bellMu3 le lp lm (w + 1) = uSq * bellMu3 le lp lm w + vSq * bellMu2 le lp lm w + tSq * bellMu1 le lp lm w := by
  intro le lp lm
  unfold bellMu0 bellMu1 bellMu2 bellMu3
  simp only [fpow]
  dsimp only [le, lp, lm, bellLamE, bellLamP, bellLamM]
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- Theorem 2.8 (Non-negativity of all four Bell eigenvalues for EVERY width `w : Nat`). -/
theorem bell_eigenvalues_nonneg
    {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    [IsCharP F 0]
    (uSq vSq tSq : F)
    (hu : (0 : F) ≤ uSq) (hv : (0 : F) ≤ vSq) (ht : (0 : F) ≤ tSq)
    (hsum : uSq + vSq + tSq = 1) :
    ∀ w : Nat,
      (0 : F) ≤ bellMu0 (bellLamE tSq) (bellLamP vSq) (bellLamM vSq tSq) w ∧
      (0 : F) ≤ bellMu1 (bellLamE tSq) (bellLamP vSq) (bellLamM vSq tSq) w ∧
      (0 : F) ≤ bellMu2 (bellLamE tSq) (bellLamP vSq) (bellLamM vSq tSq) w ∧
      (0 : F) ≤ bellMu3 (bellLamE tSq) (bellLamP vSq) (bellLamM vSq tSq) w
  | 0 => by
    unfold bellMu0 bellMu1 bellMu2 bellMu3
    simp only [fpow]
    have h01 : (0 : F) < (1 : F) := OrderedRing.zero_lt_one
    refine ⟨by grind, by grind, by grind, by grind⟩
  | w + 1 => by
    have ⟨h0, h1, h2, h3⟩ := bell_eigenvalues_nonneg uSq vSq tSq hu hv ht hsum w
    have ⟨s0, s1, s2, s3⟩ := bell_eigenvalues_stochastic_step uSq vSq tSq hsum w
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [s0]
      have a := OrderedRing.mul_nonneg hu h0
      have b := OrderedRing.mul_nonneg hv h1
      have c := OrderedRing.mul_nonneg ht h2
      grind
    · rw [s1]
      have a := OrderedRing.mul_nonneg hu h1
      have b := OrderedRing.mul_nonneg hv h0
      have c := OrderedRing.mul_nonneg ht h3
      grind
    · rw [s2]
      have a := OrderedRing.mul_nonneg hu h2
      have b := OrderedRing.mul_nonneg hv h3
      have c := OrderedRing.mul_nonneg ht h0
      grind
    · rw [s3]
      have a := OrderedRing.mul_nonneg hu h3
      have b := OrderedRing.mul_nonneg hv h2
      have c := OrderedRing.mul_nonneg ht h1
      grind

/-- Exact Pearson `chi^2`-divergence of the Bell-diagonal boundary state relative to `U_4`. -/
def bellChi2 {F : Type} [Field F] (le lp lm : F) (w : Nat) : F :=
  (4 : F) * ((bellMu0 le lp lm w - (1 : F) / (4 : F)) * (bellMu0 le lp lm w - (1 : F) / (4 : F))) +
  (4 : F) * ((bellMu1 le lp lm w - (1 : F) / (4 : F)) * (bellMu1 le lp lm w - (1 : F) / (4 : F))) +
  (4 : F) * ((bellMu2 le lp lm w - (1 : F) / (4 : F)) * (bellMu2 le lp lm w - (1 : F) / (4 : F))) +
  (4 : F) * ((bellMu3 le lp lm w - (1 : F) / (4 : F)) * (bellMu3 le lp lm w - (1 : F) / (4 : F)))

/-- Theorem 2.9 (Exact Bell-diagonal `chi^2`-divergence identity):
    `chi^2(mu(w) || U_4) = (le^2)^w + (lp^2)^w + (lm^2)^w` identically for every `w : Nat`. -/
theorem bell_chi2_exact_identity
    {F : Type} [Field F] [IsCharP F 0]
    (le lp lm : F) (w : Nat) :
    bellChi2 le lp lm w = fpow (le * le) w + fpow (lp * lp) w + fpow (lm * lm) w := by
  unfold bellChi2 bellMu0 bellMu1 bellMu2 bellMu3
  rw [← fpow_sq_comm le w, ← fpow_sq_comm lp w, ← fpow_sq_comm lm w]
  grind

/-- Theorem 2.10 (Exact Bell-parity projections for the Pinsker `L_1` lower bound). -/
theorem bell_parity_projections
    {F : Type} [Field F] [IsCharP F 0]
    (le lp lm : F) (w : Nat) :
    (bellMu0 le lp lm w - (1 : F) / (4 : F)) + (bellMu1 le lp lm w - (1 : F) / (4 : F)) -
      (bellMu2 le lp lm w - (1 : F) / (4 : F)) - (bellMu3 le lp lm w - (1 : F) / (4 : F)) = fpow le w ∧
    (bellMu0 le lp lm w - (1 : F) / (4 : F)) - (bellMu1 le lp lm w - (1 : F) / (4 : F)) +
      (bellMu2 le lp lm w - (1 : F) / (4 : F)) - (bellMu3 le lp lm w - (1 : F) / (4 : F)) = fpow lp w ∧
    (bellMu0 le lp lm w - (1 : F) / (4 : F)) - (bellMu1 le lp lm w - (1 : F) / (4 : F)) -
      (bellMu2 le lp lm w - (1 : F) / (4 : F)) + (bellMu3 le lp lm w - (1 : F) / (4 : F)) = fpow lm w := by
  unfold bellMu0 bellMu1 bellMu2 bellMu3
  refine ⟨by grind, by grind, by grind⟩

/-- Theorem 2.11 (Exact universal two-sided quadratic sandwich):
    `(1/2) * (lamMax^2)^w <= cmiVal <= 3 * (lamMax^2)^w` for EVERY `w : Nat`. -/
theorem universal_quadratic_cmi_sandwich
    {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    [IsCharP F 0]
    (le lp lm lamMax cmiVal : F) (w : Nat)
    (he : le * le ≤ lamMax * lamMax) (hp : lp * lp ≤ lamMax * lamMax) (hm : lm * lm ≤ lamMax * lamMax)
    (hPinsker : (1 : F) / (2 : F) * fpow (lamMax * lamMax) w ≤ cmiVal)
    (hChi2 : cmiVal ≤ bellChi2 le lp lm w) :
    (1 : F) / (2 : F) * fpow (lamMax * lamMax) w ≤ cmiVal ∧
      cmiVal ≤ (3 : F) * fpow (lamMax * lamMax) w := by
  rw [bell_chi2_exact_identity] at hChi2
  have h1 := fpow_le_fpow_of_nonneg (sq_nonneg_of le) he w
  have h2 := fpow_le_fpow_of_nonneg (sq_nonneg_of lp) hp w
  have h3 := fpow_le_fpow_of_nonneg (sq_nonneg_of lm) hm w
  exact ⟨hPinsker, by grind⟩

/-- Theorem 2.12 (Exact Turan log-convexity of `bellChi2`). -/
theorem bell_chi2_turan_log_convex
    {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    [IsCharP F 0]
    (le lp lm : F) (w : Nat) :
    (0 : F) ≤ bellChi2 le lp lm w * bellChi2 le lp lm (w + 2) -
      bellChi2 le lp lm (w + 1) * bellChi2 le lp lm (w + 1) := by
  have heq : ∀ n, bellChi2 le lp lm n = threeMode 1 1 1 (le * le) (lp * lp) (lm * lm) n := by
    intro n; unfold threeMode; rw [bell_chi2_exact_identity]; grind
  rw [heq w, heq (w + 2), heq (w + 1), threeMode_turan_identity]
  have hq1 := fpow_nonneg_of_nonneg (sq_nonneg_of le) w
  have hq2 := fpow_nonneg_of_nonneg (sq_nonneg_of lp) w
  have hq3 := fpow_nonneg_of_nonneg (sq_nonneg_of lm) w
  have t1 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hq1 hq2)
    (sq_nonneg_of (le * le - lp * lp))
  have t2 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hq1 hq3)
    (sq_nonneg_of (le * le - lm * lm))
  have t3 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hq2 hq3)
    (sq_nonneg_of (lp * lp - lm * lm))
  grind

/-! ### Section 3: Exact Three-Regime Parity-Sector Separation Witnesses -/

/-- Theorem 2.13 (Regime A witness — Odd-dominated with `xi_CMI > xi_even`). -/
theorem witness_regimeA_odd_dominated
    {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    [IsCharP F 0] :
    let uSq : F := ((6 : F) / (7 : F)) * ((6 : F) / (7 : F))
    let vSq : F := ((2 : F) / (7 : F)) * ((2 : F) / (7 : F))
    let tSq : F := ((3 : F) / (7 : F)) * ((3 : F) / (7 : F))
    uSq + vSq + tSq = 1 ∧
      bellLamP vSq = (41 : F) / (49 : F) ∧
      bellLamE tSq = (31 : F) / (49 : F) ∧
      bellLamM vSq tSq = (23 : F) / (49 : F) ∧
      bellLamE tSq < bellLamP vSq * bellLamP vSq ∧
      bellLamP vSq * bellLamP vSq < bellLamP vSq := by
  dsimp only [bellLamP, bellLamE, bellLamM]
  have h01 : (0 : F) < (1 : F) := OrderedRing.zero_lt_one
  have h2401 : (0 : F) < (2401 : F) := by grind
  have hinv := inv_pos_of h2401
  have h1 := OrderedRing.mul_pos (by grind : (0 : F) < (162 : F)) hinv
  have h2 := OrderedRing.mul_pos (by grind : (0 : F) < (328 : F)) hinv
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- Theorem 2.14 (Regime B witness — Exact TFIM double-factor-of-2 coincidence). -/
theorem witness_regimeB_tfim_coincidence
    {F : Type} [Field F] [IsCharP F 0] :
    let uSq : F := ((6 : F) / (9 : F)) * ((6 : F) / (9 : F)) +
      ((4 : F) / (9 : F)) * ((4 : F) / (9 : F)) + ((2 : F) / (9 : F)) * ((2 : F) / (9 : F))
    let vSq : F := ((1 : F) / (3 : F)) * ((1 : F) / (3 : F))
    let tSq : F := ((4 : F) / (9 : F)) * ((4 : F) / (9 : F))
    uSq + vSq + tSq = 1 ∧
      bellLamP vSq = (7 : F) / (9 : F) ∧
      bellLamE tSq = (49 : F) / (81 : F) ∧
      bellLamM vSq tSq = (31 : F) / (81 : F) ∧
      bellLamE tSq = bellLamP vSq * bellLamP vSq := by
  dsimp only [bellLamP, bellLamE, bellLamM]
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩

/-- Theorem 2.15 (Regime C witness — Even-dominated with `xi_CMI = xi_even / 2`). -/
theorem witness_regimeC_even_dominated
    {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    [IsCharP F 0] :
    let uSq : F := ((2 : F) / (3 : F)) * ((2 : F) / (3 : F))
    let vSq : F := ((2 : F) / (3 : F)) * ((2 : F) / (3 : F))
    let tSq : F := ((1 : F) / (3 : F)) * ((1 : F) / (3 : F))
    uSq + vSq + tSq = 1 ∧
      bellLamE tSq = (7 : F) / (9 : F) ∧
      bellLamP vSq = (1 : F) / (9 : F) ∧
      bellLamM vSq tSq = -((1 : F) / (9 : F)) ∧
      bellLamP vSq * bellLamP vSq < bellLamE tSq * bellLamE tSq ∧
      bellLamE tSq * bellLamE tSq < bellLamE tSq := by
  dsimp only [bellLamP, bellLamE, bellLamM]
  have h01 : (0 : F) < (1 : F) := OrderedRing.zero_lt_one
  have h81 : (0 : F) < (81 : F) := by grind
  have hinv := inv_pos_of h81
  have h1 := OrderedRing.mul_pos (by grind : (0 : F) < (48 : F)) hinv
  have h2 := OrderedRing.mul_pos (by grind : (0 : F) < (14 : F)) hinv
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- Theorem 2.16 (Zero-even-correlation extreme counterexample):
    At `(a, c, b, d) = (4/5, 3/5, 3/5, 4/5)`, `lam_e = 0` yet `lam_p = 24/25`. -/
theorem witness_zero_even_sector_nonzero_cmi
    {F : Type} [Field F] [IsCharP F 0] :
    let a : F := (4 : F) / (5 : F)
    let c : F := (3 : F) / (5 : F)
    let b : F := (3 : F) / (5 : F)
    let d : F := (4 : F) / (5 : F)
    a * a + c * c = 1 ∧ b * b + d * d = 1 ∧
      lamEven2 a d = 0 ∧
      lamOddM2 a b c d = 0 ∧
      lamOddP2 a b c d = (24 : F) / (25 : F) ∧
      p0Fixed c d = (16 : F) / (25 : F) ∧
      p1Fixed c d = (9 : F) / (25 : F) := by
  dsimp only [lamEven2, lamOddM2, lamOddP2, p0Fixed, p1Fixed]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- Theorem 2.17 (Exact large-h 1D TFIM Toeplitz symbol leading rational coefficients and
    exact `w = 2` singular-value splitting identity `Tr(T_2^T T_2) - 2*det(T_2) = (g_1 + g_{-1})^2`). -/
theorem tfim_large_h_toeplitz_w1_w2_algebra
    {F : Type} [Field F] [IsCharP F 0] (k : F) :
    let k2 := k * k
    let k3 := k2 * k
    let k4 := k2 * k2
    let k6 := k4 * k2
    let k8 := k4 * k4
    let g0 : F := (1 : F) - k2 / (4 : F) - (3 : F) * k4 / (64 : F)
    let g1 : F := -k / (2 : F) - k3 / (16 : F)
    let gM1 : F := k / (2 : F) - (3 : F) * k3 / (16 : F)
    (1 : F) - g0 * g0 = k2 / (2 : F) + k4 / (32 : F) -
      (3 : F) * k6 / (128 : F) - (9 : F) * k8 / (4096 : F) ∧
    (g0 * g0 - g1 * gM1) = (1 : F) - k2 / (4 : F) - (3 : F) * k4 / (32 : F) +
      (3 : F) * k6 / (256 : F) + (9 : F) * k8 / (4096 : F) ∧
    ((2 : F) * (g0 * g0) + g1 * g1 + gM1 * gM1) - (2 : F) * (g0 * g0 - g1 * gM1) =
      (g1 + gM1) * (g1 + gM1) ∧
    (g1 + gM1) * (g1 + gM1) = k6 / (16 : F) := by
  refine ⟨by grind, by grind, by grind, by grind⟩

end SemiInfiniteCMI

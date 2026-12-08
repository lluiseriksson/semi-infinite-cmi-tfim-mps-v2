import Init.Grind.Ring
import Init.Grind.Ordered

/-!
# SemiInfiniteCMICore: Standalone Zero-Mathlib Lean 4.36.0 Foundation

Self-contained algebraic core for ARR-2026-7X027P5YTZ9M88CK (v2):
- Pillar 1: Exact pure-state semi-infinite cancellation, two-site unit-cell averaging
  defect, SSA monotonicity/convexity/telescoping, GHZ cat-state obstruction, and
  algebraic A-CMI / Fawzi-Renner recovery-width inequalities.
- Pillar 3: Two-mode and three-mode strictly increasing ratio / Turan log-convexity
  identities, finite-window pre-asymptotic estimator bias, and exact half-shifted
  Richardson safe-rate contraction under the artanh bracket.

Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
Record: ARR-2026-7X027P5YTZ9M88CK (v2)
License: MIT
-/

namespace SemiInfiniteCMI

open Lean.Grind

/-! ### Section 0: Pure-Field Powers and Ordered-Field Helpers -/

/-- Pure-field natural power `fpow x n = x^n` requiring only `Lean.Grind.Field F`. -/
def fpow {F : Type} [Field F] (x : F) : Nat → F
  | 0 => 1
  | n + 1 => fpow x n * x

theorem fpow_sq_comm {F : Type} [Field F] (x : F) :
    ∀ w : Nat, fpow x w * fpow x w = fpow (x * x) w
  | 0 => by simp only [fpow]; grind
  | w + 1 => by
    have ih := fpow_sq_comm x w
    simp only [fpow]
    have hre : (fpow x w * x) * (fpow x w * x) = (fpow x w * fpow x w) * (x * x) := by grind
    rw [hre, ih]

theorem fpow_pos_of_pos
    {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    {q : F} (hq : (0 : F) < q) : ∀ n : Nat, (0 : F) < fpow q n
  | 0 => by simp only [fpow]; exact OrderedRing.zero_lt_one
  | n + 1 => by simp only [fpow]; exact OrderedRing.mul_pos (fpow_pos_of_pos hq n) hq

theorem fpow_nonneg_of_nonneg
    {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    {x : F} (hx : (0 : F) ≤ x) : ∀ n : Nat, (0 : F) ≤ fpow x n
  | 0 => by
    simp only [fpow]
    have h1 : (0 : F) < (1 : F) := OrderedRing.zero_lt_one
    grind
  | n + 1 => by
    simp only [fpow]
    exact OrderedRing.mul_nonneg (fpow_nonneg_of_nonneg hx n) hx

theorem fpow_le_fpow_of_nonneg
    {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    {x y : F} (hx : (0 : F) ≤ x) (hxy : x ≤ y) : ∀ n : Nat, fpow x n ≤ fpow y n
  | 0 => by simp only [fpow]; grind
  | n + 1 => by
    have ih := fpow_le_fpow_of_nonneg hx hxy n
    have hy : (0 : F) ≤ y := by grind
    have hxn : (0 : F) ≤ fpow x n := fpow_nonneg_of_nonneg hx n
    simp only [fpow]
    have h1 := OrderedRing.mul_nonneg hxn (by grind : (0 : F) ≤ y - x)
    have h2 := OrderedRing.mul_nonneg (by grind : (0 : F) ≤ fpow y n - fpow x n) hy
    grind

theorem sq_nonneg_of
    {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    (x : F) : (0 : F) ≤ x * x := by
  by_cases h : (0 : F) ≤ x
  · exact OrderedRing.mul_nonneg h h
  · have hn : (0 : F) ≤ -x := by grind
    have hm := OrderedRing.mul_nonneg hn hn
    grind

theorem inv_pos_of
    {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    {x : F} (hx : (0 : F) < x) : (0 : F) < x⁻¹ := by
  by_cases h : (0 : F) < x⁻¹
  · exact h
  · exfalso
    have hneg : (0 : F) ≤ -(x⁻¹) := by grind
    have hmul := OrderedRing.mul_nonneg (by grind : (0 : F) ≤ x) hneg
    have hone : x * x⁻¹ = 1 := by grind
    have h01 : (0 : F) < (1 : F) := OrderedRing.zero_lt_one
    grind

/-! ### Section 1: Pure-State Semi-Infinite Cancellation & Two-Site Unit-Cell Averaging -/

/-- Conditional mutual information `I(A : C | B) = S(AB) + S(BC) - S(B) - S(ABC)`. -/
def cmi {F : Type} [Field F] (sAB sBC sB sABC : F) : F :=
  sAB + sBC - sB - sABC

/-- Theorem 1.1: For a globally pure state (`sABC = 0`) with complement-entropy symmetry
    (`sAB = sC`, `sBC = sA`) and 1-site translation invariance (`sA = sCut`, `sC = sCut`),
    the semi-infinite CMI reduces identically to `2 * sCut - sB`. -/
theorem semi_infinite_pure_cmi_identity
    {F : Type} [Field F]
    (sAB sBC sB sABC sA sC sCut : F)
    (hpure : sABC = 0) (hAB : sAB = sC) (hBC : sBC = sA)
    (hA : sA = sCut) (hC : sC = sCut) :
    cmi sAB sBC sB sABC = (2 : F) * sCut - sB := by
  unfold cmi
  grind

/-- Two-site periodic average `avgTwo x y = (x + y) / 2`. -/
def avgTwo {F : Type} [Field F] (x y : F) : F :=
  (x + y) / (2 : F)

/-- Theorem 1.2 (Odd-width automatic cancellation): For a 2-site periodic pure state and
    odd collar width `w`, left and right boundaries lie on opposite inequivalent cuts
    (`s0` and `s1`), so `I^(shift)(w) = 2 * sBar - sB^(shift)(w)` without shift-averaging `sB`. -/
theorem two_site_odd_width_exact_cancellation
    {F : Type} [Field F] [IsCharP F 0]
    (s0 s1 sB0 : F) :
    cmi s0 s1 sB0 0 = (2 : F) * avgTwo s0 s1 - sB0 := by
  unfold cmi avgTwo
  grind

/-- Theorem 1.3 (Even-width unaveraged systematic bias): For a 2-site periodic pure state
    and even collar width `w`, substituting `2 * sBar - sB0` without averaging `sB`
    incurs the exact systematic bias `s1 - s0`. -/
theorem two_site_even_width_unaveraged_bias
    {F : Type} [Field F] [IsCharP F 0]
    (s0 s1 sB0 : F) :
    ((2 : F) * avgTwo s0 s1 - sB0) - cmi s0 s0 sB0 0 = s1 - s0 := by
  unfold cmi avgTwo
  grind

/-- Theorem 1.4 (Exact cancellation under two-shift averaging): Averaging both cuts and
    both block starting positions `(sB0, sB1)` cancels the even-width bias identically. -/
theorem two_site_even_width_averaged_exact
    {F : Type} [Field F] [IsCharP F 0]
    (s0 s1 sB0 sB1 : F) :
    avgTwo (cmi s0 s0 sB0 0) (cmi s1 s1 sB1 0) =
      (2 : F) * avgTwo s0 s1 - avgTwo sB0 sB1 := by
  unfold cmi avgTwo
  grind

/-! ### Section 2: Strong Subadditivity (SSA) Monotonicity, Convexity & Telescoping -/

/-- Semi-infinite CMI sequence `I(w) = 2 * sCut - sB(w)`. -/
def cmiSeq {F : Type} [Field F] (sCut : F) (sB : Nat → F) (w : Nat) : F :=
  (2 : F) * sCut - sB w

/-- Marginal block-entropy increment `delta(w) = sB(w + 1) - sB(w)`. -/
def marginalEntropy {F : Type} [Field F] (sB : Nat → F) (w : Nat) : F :=
  sB (w + 1) - sB w

/-- Theorem 1.5 (SSA one-step descent identity): `I(w) - I(w + 1) = delta(w)`. -/
theorem cmi_step_eq_marginal
    {F : Type} [Field F] (sCut : F) (sB : Nat → F) (w : Nat) :
    cmiSeq sCut sB w - cmiSeq sCut sB (w + 1) = marginalEntropy sB w := by
  unfold cmiSeq marginalEntropy
  grind

/-- Theorem 1.6 (SSA monotonicity): Non-negative marginal increments imply
    non-increasing semi-infinite CMI (`I(w + 1) <= I(w)`). -/
theorem cmi_antitone_of_monotone_block_entropy
    {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    (sCut : F) (sB : Nat → F) (w : Nat)
    (hmono : sB w ≤ sB (w + 1)) :
    cmiSeq sCut sB (w + 1) ≤ cmiSeq sCut sB w := by
  unfold cmiSeq
  grind

/-- Theorem 1.7 (SSA discrete convexity): Concavity of block entropy implies
    discrete convexity of semi-infinite CMI (`I(w + 2) - 2*I(w + 1) + I(w) >= 0`). -/
theorem cmi_discrete_convex_of_ssa
    {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    (sCut : F) (sB : Nat → F) (w : Nat)
    (hssa : marginalEntropy sB (w + 1) ≤ marginalEntropy sB w) :
    (0 : F) ≤ cmiSeq sCut sB (w + 2) - (2 : F) * cmiSeq sCut sB (w + 1) + cmiSeq sCut sB w := by
  unfold cmiSeq marginalEntropy at *
  grind

/-- Finite sum of marginal increments from `w` to `w + n - 1`. -/
def marginalSum {F : Type} [Field F] (sB : Nat → F) (w : Nat) : Nat → F
  | 0 => 0
  | n + 1 => marginalSum sB w n + marginalEntropy sB (w + n)

/-- Theorem 1.8 (Exact finite telescoping representation):
    `I(w) = I(w + n) + sum_{k=0}^{n-1} delta(w + k)` for every `w, n : Nat`. -/
theorem cmi_telescoping_sum
    {F : Type} [Field F] (sCut : F) (sB : Nat → F) (w n : Nat) :
    cmiSeq sCut sB w = cmiSeq sCut sB (w + n) + marginalSum sB w n := by
  induction n with
  | zero =>
    simp only [marginalSum, Nat.add_zero]
    grind
  | succ k ih =>
    simp only [marginalSum]
    have hstep := cmi_step_eq_marginal sCut sB (w + k)
    have hadd : w + (k + 1) = (w + k) + 1 := by omega
    rw [hadd]
    grind

/-! ### Section 3: Ferromagnetic GHZ / Symmetric Cat-State Obstruction -/

/-- Theorem 1.9 (Symmetric cat-state obstruction): Adding a topological/cat offset
    `catOffset` to both `sCut` and `sB(w)` shifts `I(w)` upward by `+catOffset`. -/
theorem symmetric_cat_state_cmi_obstruction
    {F : Type} [Field F]
    (sCutSB sBSB catOffset : F) :
    cmi (sCutSB + catOffset) (sCutSB + catOffset) (sBSB + catOffset) 0 =
      cmi sCutSB sCutSB sBSB 0 + catOffset := by
  unfold cmi
  grind

/-- Corollary 1.10 (GHZ exact non-decay witness): `2 * ln2 - ln2 = ln2 > 0`. -/
theorem ghz_exact_cmi_floor
    {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    (ln2 : F) (hpos : (0 : F) < ln2) :
    cmi ln2 ln2 ln2 0 = ln2 ∧ (0 : F) < cmi ln2 ln2 ln2 0 := by
  unfold cmi
  exact ⟨by grind, by grind⟩

/-! ### Section 4: Algebraic A-CMI / Fawzi-Renner Recovery Bridge -/

/-- Theorem 1.11 (Algebraic A-CMI fidelity-defect envelope):
    `2 * deltaF <= I <= K * q^w <= 2 * eps` guarantees `deltaF <= eps`. -/
theorem acmi_fidelity_threshold_bridge
    {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    (deltaF cmiVal K qw eps : F)
    (hFR : (2 : F) * deltaF ≤ cmiVal)
    (hACMI : cmiVal ≤ K * qw)
    (hthr : K * qw ≤ (2 : F) * eps) :
    deltaF ≤ eps := by
  have h1 : (0 : F) ≤ (2 : F) * (eps - deltaF) := by grind
  have h2 : (0 : F) < (2 : F) := by
    have h01 : (0 : F) < (1 : F) := OrderedRing.zero_lt_one
    grind
  have hinv := inv_pos_of h2
  have hmul := OrderedRing.mul_nonneg (by grind : (0 : F) ≤ (2 : F)⁻¹) h1
  have hre : (2 : F)⁻¹ * ((2 : F) * (eps - deltaF)) = eps - deltaF := by grind
  grind

/-! ### Section 5: Multi-Mode Strictly Increasing Ratio & Turan Log-Convexity -/

/-- Two-exponential decay profile `I2(w) = c1 * q1^w + c2 * q2^w`. -/
def twoMode {F : Type} [Field F] (c1 c2 q1 q2 : F) (w : Nat) : F :=
  c1 * fpow q1 w + c2 * fpow q2 w

/-- Positivity of a positive two-mode mixture. -/
theorem twoMode_pos
    {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    {c1 c2 q1 q2 : F} (hc1 : (0 : F) < c1) (hc2 : (0 : F) < c2)
    (hq1 : (0 : F) < q1) (hq2 : (0 : F) < q2) (w : Nat) :
    (0 : F) < twoMode c1 c2 q1 q2 w := by
  unfold twoMode
  have h1 := OrderedRing.mul_pos hc1 (fpow_pos_of_pos hq1 w)
  have h2 := OrderedRing.mul_pos hc2 (fpow_pos_of_pos hq2 w)
  grind

/-- Theorem 3.1 (Exact two-mode Turan log-convexity identity):
    `I2(w) * I2(w + 2) - I2(w + 1)^2 = c1 * c2 * q1^w * q2^w * (q1 - q2)^2`. -/
theorem twoMode_turan_identity
    {F : Type} [Field F]
    (c1 c2 q1 q2 : F) (w : Nat) :
    twoMode c1 c2 q1 q2 w * twoMode c1 c2 q1 q2 (w + 2) -
      twoMode c1 c2 q1 q2 (w + 1) * twoMode c1 c2 q1 q2 (w + 1) =
    c1 * c2 * fpow q1 w * fpow q2 w * ((q1 - q2) * (q1 - q2)) := by
  unfold twoMode
  simp only [fpow]
  grind

/-- Theorem 3.2 (Strict monotonicity of the discrete ratio `R(w) = I(w+1)/I(w)`):
    For any two-mode mixture with `c1, c2 > 0` and `0 < q2 < q1`, `R(w) < R(w + 1)`. -/
theorem twoMode_ratio_strictly_increasing
    {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    (c1 c2 q1 q2 : F) (w : Nat)
    (hc1 : (0 : F) < c1) (hc2 : (0 : F) < c2)
    (hq2 : (0 : F) < q2) (hlt : q2 < q1) :
    twoMode c1 c2 q1 q2 (w + 1) / twoMode c1 c2 q1 q2 w <
      twoMode c1 c2 q1 q2 (w + 2) / twoMode c1 c2 q1 q2 (w + 1) := by
  have hq1 : (0 : F) < q1 := by grind
  have hIw : (0 : F) < twoMode c1 c2 q1 q2 w := twoMode_pos hc1 hc2 hq1 hq2 w
  have hIw1 : (0 : F) < twoMode c1 c2 q1 q2 (w + 1) := twoMode_pos hc1 hc2 hq1 hq2 (w + 1)
  have htid := twoMode_turan_identity c1 c2 q1 q2 w
  have hdiff_pos : (0 : F) < q1 - q2 := by grind
  have hsq_pos : (0 : F) < (q1 - q2) * (q1 - q2) := OrderedRing.mul_pos hdiff_pos hdiff_pos
  have hnum_pos : (0 : F) < c1 * c2 * fpow q1 w * fpow q2 w * ((q1 - q2) * (q1 - q2)) := by
    have ha := OrderedRing.mul_pos hc1 hc2
    have hb := OrderedRing.mul_pos ha (fpow_pos_of_pos hq1 w)
    have hc := OrderedRing.mul_pos hb (fpow_pos_of_pos hq2 w)
    exact OrderedRing.mul_pos hc hsq_pos
  have hprod_pos : (0 : F) < twoMode c1 c2 q1 q2 w * twoMode c1 c2 q1 q2 (w + 1) :=
    OrderedRing.mul_pos hIw hIw1
  have hinv := inv_pos_of hprod_pos
  have hq_pos := OrderedRing.mul_pos hnum_pos hinv
  have hdiff_eq :
      twoMode c1 c2 q1 q2 (w + 2) / twoMode c1 c2 q1 q2 (w + 1) -
        twoMode c1 c2 q1 q2 (w + 1) / twoMode c1 c2 q1 q2 w =
      (twoMode c1 c2 q1 q2 w * twoMode c1 c2 q1 q2 (w + 2) -
        twoMode c1 c2 q1 q2 (w + 1) * twoMode c1 c2 q1 q2 (w + 1)) *
        (twoMode c1 c2 q1 q2 w * twoMode c1 c2 q1 q2 (w + 1))⁻¹ := by
    grind
  rw [htid] at hdiff_eq
  grind

/-- Theorem 3.3 (Exact two-mode ratio strict bracket): `q2 < I2(w+1)/I2(w) < q1`. -/
theorem twoMode_ratio_bracket
    {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    (c1 c2 q1 q2 : F) (w : Nat)
    (hc1 : (0 : F) < c1) (hc2 : (0 : F) < c2)
    (hq2 : (0 : F) < q2) (hlt : q2 < q1) :
    q2 < twoMode c1 c2 q1 q2 (w + 1) / twoMode c1 c2 q1 q2 w ∧
      twoMode c1 c2 q1 q2 (w + 1) / twoMode c1 c2 q1 q2 w < q1 := by
  have hq1 : (0 : F) < q1 := by grind
  have hIw : (0 : F) < twoMode c1 c2 q1 q2 w := twoMode_pos hc1 hc2 hq1 hq2 w
  have hinv := inv_pos_of hIw
  have hp1 : (0 : F) < c1 * fpow q1 w * (q1 - q2) := by
    have ha := OrderedRing.mul_pos hc1 (fpow_pos_of_pos hq1 w)
    exact OrderedRing.mul_pos ha (by grind)
  have hp2 : (0 : F) < c2 * fpow q2 w * (q1 - q2) := by
    have ha := OrderedRing.mul_pos hc2 (fpow_pos_of_pos hq2 w)
    exact OrderedRing.mul_pos ha (by grind)
  constructor
  · have hne : c1 * fpow q1 w + c2 * fpow q2 w ≠ 0 := by
      unfold twoMode at hIw; grind
    have heq : twoMode c1 c2 q1 q2 (w + 1) / twoMode c1 c2 q1 q2 w - q2 =
        (c1 * fpow q1 w * (q1 - q2)) * (twoMode c1 c2 q1 q2 w)⁻¹ := by
      unfold twoMode; simp only [fpow]; grind
    have hm := OrderedRing.mul_pos hp1 hinv
    grind
  · have hne : c1 * fpow q1 w + c2 * fpow q2 w ≠ 0 := by
      unfold twoMode at hIw; grind
    have heq : q1 - twoMode c1 c2 q1 q2 (w + 1) / twoMode c1 c2 q1 q2 w =
        (c2 * fpow q2 w * (q1 - q2)) * (twoMode c1 c2 q1 q2 w)⁻¹ := by
      unfold twoMode; simp only [fpow]; grind
    have hm := OrderedRing.mul_pos hp2 hinv
    grind

/-- Three-exponential decay profile `I3(w) = c1*q1^w + c2*q2^w + c3*q3^w`. -/
def threeMode {F : Type} [Field F] (c1 c2 c3 q1 q2 q3 : F) (w : Nat) : F :=
  c1 * fpow q1 w + c2 * fpow q2 w + c3 * fpow q3 w

/-- Theorem 3.4 (Exact three-mode Turan identity):
    `I3(w)*I3(w+2) - I3(w+1)^2` is an exact sum of pairwise squares. -/
theorem threeMode_turan_identity
    {F : Type} [Field F]
    (c1 c2 c3 q1 q2 q3 : F) (w : Nat) :
    threeMode c1 c2 c3 q1 q2 q3 w * threeMode c1 c2 c3 q1 q2 q3 (w + 2) -
      threeMode c1 c2 c3 q1 q2 q3 (w + 1) * threeMode c1 c2 c3 q1 q2 q3 (w + 1) =
    c1 * c2 * fpow q1 w * fpow q2 w * ((q1 - q2) * (q1 - q2)) +
    c1 * c3 * fpow q1 w * fpow q3 w * ((q1 - q3) * (q1 - q3)) +
    c2 * c3 * fpow q2 w * fpow q3 w * ((q2 - q3) * (q2 - q3)) := by
  unfold threeMode
  simp only [fpow]
  grind

/-! ### Section 6: Pre-Asymptotic Estimator Bias & Half-Shifted Richardson Contraction -/

/-- Exact rational lower bound on `g(w) = (w + 1/2) * ln(1 + 1/w)` from the 2-term
    artanh series `1 + 1 / (3 * (2*w + 1)^2)`. -/
def gLower {F : Type} [Field F] (w : F) : F :=
  (1 : F) + (1 : F) / ((3 : F) * (((2 : F) * w + (1 : F)) * ((2 : F) * w + (1 : F))))

/-- Exact rational upper bound on `g(w) = (w + 1/2) * ln(1 + 1/w)` from the artanh
    geometric-tail majorant. -/
def gUpper {F : Type} [Field F] (w : F) : F :=
  gLower w + (1 : F) / ((20 : F) * w * (w + (1 : F)) * (((2 : F) * w + (1 : F)) * ((2 : F) * w + (1 : F))))

/-- Half-shifted Richardson rate estimator:
    `alpha_safe(w) = (w + 3/2) * r(w + 1) - (w + 1/2) * r(w)`. -/
def halfShiftedRichardson {F : Type} [Field F] (w rW rW1 : F) : F :=
  (w + (3 : F) / (2 : F)) * rW1 - (w + (1 : F) / (2 : F)) * rW

/-- Theorem 3.5 (Exact power-law bias of naive local rate estimator):
    For `r(w) = alphaInf + gamma * Lambda(w)` with `gamma > 0` and midpoint bound
    `Lambda(w) > 2 / (2*w + 1)`, the local decay rate strictly overestimates `alphaInf`
    by more than `2*gamma / (2*w + 1)`. -/
theorem naive_rate_overestimates_asymptotic
    {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    (alphaInf gamma w lamW : F)
    (hgamma : (0 : F) < gamma) (hw : (1 : F) ≤ w)
    (hmid : (2 : F) / ((2 : F) * w + (1 : F)) < lamW) :
    alphaInf + (2 : F) * gamma / ((2 : F) * w + (1 : F)) < alphaInf + gamma * lamW := by
  have hsub : (0 : F) < lamW - (2 : F) / ((2 : F) * w + (1 : F)) := by grind
  have hmul := OrderedRing.mul_pos hgamma hsub
  have h01 : (0 : F) < (1 : F) := OrderedRing.zero_lt_one
  have hden : (0 : F) < (2 : F) * w + (1 : F) := by grind
  have hre : gamma * (lamW - (2 : F) / ((2 : F) * w + (1 : F))) =
      (alphaInf + gamma * lamW) - (alphaInf + (2 : F) * gamma / ((2 : F) * w + (1 : F))) := by
    grind
  grind

/-- Theorem 3.6 (Exact algebraic identity for half-shifted Richardson on power-law decay). -/
theorem halfShiftedRichardson_exact_decomposition
    {F : Type} [Field F] [IsCharP F 0]
    (alphaInf gamma w lamW lamW1 : F) :
    halfShiftedRichardson w (alphaInf + gamma * lamW) (alphaInf + gamma * lamW1) =
      alphaInf + gamma * ((w + (3 : F) / (2 : F)) * lamW1 - (w + (1 : F) / (2 : F)) * lamW) := by
  unfold halfShiftedRichardson
  grind

private theorem mul_one_div_eq {F : Type} [Field F] {a b c : F}
    (hb : b ≠ 0) (heq : a = c * b) : a * ((1 : F) / b) = c := by
  grind

private theorem inv_mul_cancel_aux {F : Type} [Field F] {a b : F}
    (ha : a ≠ 0) : a⁻¹ * (a * b) = b := by
  grind

/-- Theorem 3.7 (Pure polynomial proof of strict monotonicity of the artanh bracket):
    For every `w >= 1`, `gUpper (w + 1) < gLower w`. Clearing the positive denominator
    `60 * (w+1) * (w+2) * (2*w+1)^2 * (2*w+3)^2` yields the strictly positive cubic
    `160*w^3 + 628*w^2 + 788*w + 317 > 0`. -/
theorem artanh_bracket_strict_descent
    {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    (w : F) (hw : (1 : F) ≤ w) :
    gUpper (w + (1 : F)) < gLower w := by
  unfold gUpper gLower
  have h01 : (0 : F) < (1 : F) := OrderedRing.zero_lt_one
  let d1 : F := (2 : F) * w + (1 : F)
  let d2 : F := (2 : F) * (w + (1 : F)) + (1 : F)
  let p : F := (w + (1 : F)) * (w + (1 : F) + (1 : F))
  have hd1 : (0 : F) < d1 := by dsimp only [d1]; grind
  have hd2 : (0 : F) < d2 := by dsimp only [d2]; grind
  have hp : (0 : F) < p := by
    dsimp only [p]
    exact OrderedRing.mul_pos (by grind) (by grind)
  have hsq1 : (0 : F) < d1 * d1 := OrderedRing.mul_pos hd1 hd1
  have hsq2 : (0 : F) < d2 * d2 := OrderedRing.mul_pos hd2 hd2
  have h60 : (0 : F) < (60 : F) := by grind
  let D : F := (60 : F) * p * (d1 * d1) * (d2 * d2)
  have hD_pos : (0 : F) < D := by
    dsimp only [D]
    have ha := OrderedRing.mul_pos h60 hp
    have hb := OrderedRing.mul_pos ha hsq1
    exact OrderedRing.mul_pos hb hsq2
  have hw_pos : (0 : F) < w := by grind
  have hwsq : (0 : F) < w * w := OrderedRing.mul_pos hw_pos hw_pos
  have hwcu : (0 : F) < w * w * w := OrderedRing.mul_pos hwsq hw_pos
  have hnum_pos : (0 : F) <
      (160 : F) * (w * w * w) + (628 : F) * (w * w) + (788 : F) * w + (317 : F) := by
    have t1 := OrderedRing.mul_pos (by grind : (0 : F) < (160 : F)) hwcu
    have t2 := OrderedRing.mul_pos (by grind : (0 : F) < (628 : F)) hwsq
    have t3 := OrderedRing.mul_pos (by grind : (0 : F) < (788 : F)) hw_pos
    grind
  have hne1 : (3 : F) * (d1 * d1) ≠ 0 := by
    have hpos := OrderedRing.mul_pos (by grind : (0 : F) < (3 : F)) hsq1; grind
  have hne2 : (3 : F) * (d2 * d2) ≠ 0 := by
    have hpos := OrderedRing.mul_pos (by grind : (0 : F) < (3 : F)) hsq2; grind
  have hne3 : (20 : F) * p * (d2 * d2) ≠ 0 := by
    have hpos := OrderedRing.mul_pos (OrderedRing.mul_pos (by grind : (0 : F) < (20 : F)) hp) hsq2; grind
  have h1 : D * ((1 : F) / ((3 : F) * (d1 * d1))) = (20 : F) * p * (d2 * d2) :=
    mul_one_div_eq hne1 (by dsimp only [D]; grind)
  have h2 : D * ((1 : F) / ((3 : F) * (d2 * d2))) = (20 : F) * p * (d1 * d1) :=
    mul_one_div_eq hne2 (by dsimp only [D]; grind)
  have h3 : D * ((1 : F) / ((20 : F) * p * (d2 * d2))) = (3 : F) * (d1 * d1) :=
    mul_one_div_eq hne3 (by dsimp only [D]; grind)
  have hpoly :
      (20 : F) * p * (d2 * d2) - (20 : F) * p * (d1 * d1) - (3 : F) * (d1 * d1) =
      (160 : F) * (w * w * w) + (628 : F) * (w * w) + (788 : F) * w + (317 : F) := by
    dsimp only [d1, d2, p]
    grind
  let lhs : F := ((1 : F) + (1 : F) / ((3 : F) * (d1 * d1))) -
      ((1 : F) + (1 : F) / ((3 : F) * (d2 * d2)) + (1 : F) / ((20 : F) * p * (d2 * d2)))
  have hprod : D * lhs =
      (160 : F) * (w * w * w) + (628 : F) * (w * w) + (788 : F) * w + (317 : F) := by
    have hlin : D * lhs =
        D * ((1 : F) / ((3 : F) * (d1 * d1))) -
        D * ((1 : F) / ((3 : F) * (d2 * d2))) -
        D * ((1 : F) / ((20 : F) * p * (d2 * d2))) := by
      dsimp only [lhs]; grind
    rw [hlin, h1, h2, h3, hpoly]
  have hinv := inv_pos_of hD_pos
  have hpos := OrderedRing.mul_pos hinv hnum_pos
  have hcancel : D⁻¹ * (D * lhs) = lhs := inv_mul_cancel_aux (by grind : D ≠ 0)
  rw [hprod] at hcancel
  have hlhs_pos : (0 : F) < lhs := by rw [← hcancel]; exact hpos
  dsimp only [lhs, d1, d2, p] at hlhs_pos
  have heq_p : (20 : F) * (w + (1 : F)) * (w + (1 : F) + (1 : F)) *
      (((2 : F) * (w + (1 : F)) + (1 : F)) * ((2 : F) * (w + (1 : F)) + (1 : F))) =
      (20 : F) * ((w + (1 : F)) * (w + (1 : F) + (1 : F))) *
      (((2 : F) * (w + (1 : F)) + (1 : F)) * ((2 : F) * (w + (1 : F)) + (1 : F))) := by grind
  rw [heq_p]
  grind

/-- Theorem 3.8 (Conservative A-CMI-valid half-shifted Richardson theorem):
    For any pure power-law-prefactored exponential profile `I(w) = C * w^(-gamma) * exp(-alphaInf * w)`
    with `gamma > 0` whose log-increment satisfies the exact artanh bracket,
    `alpha_safe(w) < alphaInf` strictly for EVERY `w >= 1`. -/
theorem halfShiftedRichardson_strictly_conservative
    {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    [IsCharP F 0]
    (alphaInf gamma w lamW lamW1 : F)
    (hgamma : (0 : F) < gamma) (hw : (1 : F) ≤ w)
    (hlo : gLower w ≤ (w + (1 : F) / (2 : F)) * lamW)
    (hhi : (w + (3 : F) / (2 : F)) * lamW1 ≤ gUpper (w + (1 : F))) :
    halfShiftedRichardson w (alphaInf + gamma * lamW) (alphaInf + gamma * lamW1) < alphaInf := by
  have hdec := halfShiftedRichardson_exact_decomposition alphaInf gamma w lamW lamW1
  have hdesc := artanh_bracket_strict_descent w hw
  have hneg : (0 : F) < (w + (1 : F) / (2 : F)) * lamW - (w + (3 : F) / (2 : F)) * lamW1 := by
    grind
  have hmul := OrderedRing.mul_pos hgamma hneg
  grind

/-- Theorem 3.9 (Explicit `O(1/w^3)` accuracy bound for half-shifted Richardson):
    `alphaInf - alpha_safe(w) <= gamma * (gUpper w - gLower (w + 1))`. -/
theorem halfShiftedRichardson_cubic_error_bound
    {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    [IsCharP F 0]
    (alphaInf gamma w lamW lamW1 : F)
    (hgamma : (0 : F) < gamma)
    (hhiW : (w + (1 : F) / (2 : F)) * lamW ≤ gUpper w)
    (hloW1 : gLower (w + (1 : F)) ≤ (w + (3 : F) / (2 : F)) * lamW1) :
    alphaInf - halfShiftedRichardson w (alphaInf + gamma * lamW) (alphaInf + gamma * lamW1) ≤
      gamma * (gUpper w - gLower (w + (1 : F))) := by
  have hdec := halfShiftedRichardson_exact_decomposition alphaInf gamma w lamW lamW1
  have hnn : (0 : F) ≤ (gUpper w - gLower (w + (1 : F))) -
      ((w + (1 : F) / (2 : F)) * lamW - (w + (3 : F) / (2 : F)) * lamW1) := by grind
  have hmul := OrderedRing.mul_nonneg (by grind : (0 : F) ≤ gamma) hnn
  grind

end SemiInfiniteCMI

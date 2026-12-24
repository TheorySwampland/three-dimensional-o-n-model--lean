module

public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Tail
public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Random
import ONModel3D.StatisticalMechanics.Stiffness.Retain.Detour
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A stretched exponential tail bounds every moment, in particular every moment of
the weights. A power of a weighted sum is bounded by the weighted sum of powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain

open Filter MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {D : Ω → Set Site}
  {C c : ℝ} {p : ℝ≥0∞} {x : Site}

theorem summable_stretch (hc : 0 < c) (m : ℕ) :
    Summable fun l : ℕ => (2 * ((l:ℝ) + 1) + 5) ^ m * stretch c l := by
  obtain ⟨K, hK, h⟩ := exists_stretch_pow hc (m+2)
  have hs : Summable fun l : ℕ => 7 ^ m * Real.exp c * K * (1 / ((l:ℝ) + 1) ^ 2) := by
    refine Summable.mul_left _ ?_
    exact_mod_cast (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine Summable.of_nonneg_of_le (fun l => mul_nonneg (by positivity) (stretch_pos _ _).le)
    (fun l => ?_) hs
  have hl : (0:ℝ) < (l:ℝ) + 1 := by positivity
  have h1 : (2 * ((l:ℝ) + 1) + 5) ^ m ≤ 7 ^ m * ((l:ℝ) + 1) ^ m := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    linarith only [(Nat.cast_nonneg l : (0:ℝ) ≤ l)]
  have h2 : stretch c l ≤ Real.exp c * stretch c ((l:ℝ) + 1) := by
    have := stretch_sub hc.le (l+1) 1
    simpa using this
  have h3 := (h ((l:ℝ) + 1) hl.le).trans (mul_le_of_le_one_right (by linarith only [hK])
    (stretch_le_one (half_pos hc).le hl.le))
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  calc
    _ ≤ 7 ^ m * ((l:ℝ) + 1) ^ m * (Real.exp c * stretch c ((l:ℝ) + 1)) * ((l:ℝ) + 1) ^ 2 := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (stretch_pos _ _).le (by positivity))
        (by positivity)
    _ = 7 ^ m * Real.exp c * (((l:ℝ) + 1) ^ (m+2) * stretch c ((l:ℝ) + 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- The moments of an integer random variable with a stretched exponential tail. -/
theorem exists_moment (hC : 0 ≤ C) (hc : 0 < c) (m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X : Ω → ℕ} {p : ℝ≥0∞}, Measurable X →
      Q Set.univ ≤ p → (∀ l : ℕ, Q {ω | l < X ω} ≤ p * ENNReal.ofReal (C * stretch c l)) →
        ∫⁻ ω, ENNReal.ofReal ((2 * (X ω : ℝ) + 5) ^ m) ∂Q ≤ p * ENNReal.ofReal K := by
  have hs := (summable_stretch hc m).mul_left C
  have hn (l : ℕ) : 0 ≤ C * ((2 * ((l:ℝ) + 1) + 5) ^ m * stretch c l) :=
    mul_nonneg hC (mul_nonneg (by positivity) (stretch_pos _ _).le)
  refine ⟨5 ^ m + ∑' l : ℕ, C * ((2 * ((l:ℝ) + 1) + 5) ^ m * stretch c l),
    add_nonneg (by positivity) (tsum_nonneg hn), fun {Ω _ Q X p} hX hQ h => ?_⟩
  let g (l : ℕ) (ω : Ω) : ℝ≥0∞ :=
    {ω | l < X ω}.indicator (fun _ => ENNReal.ofReal ((2 * ((l:ℝ) + 1) + 5) ^ m)) ω
  have hm (l : ℕ) : MeasurableSet {ω | l < X ω} := measurableSet_lt measurable_const hX
  have hle (ω : Ω) : ENNReal.ofReal ((2 * (X ω : ℝ) + 5) ^ m) ≤
      ENNReal.ofReal (5 ^ m) + ∑' l, g l ω := by
    rcases h0 : X ω with _ | l
    · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (zero_le))
      simp
    · refine le_trans ?_ (le_add_of_nonneg_left (zero_le))
      refine le_trans (le_of_eq ?_) (le_tsum (fun l => g l ω) l)
      rw [show g l ω = ENNReal.ofReal ((2 * ((l:ℝ) + 1) + 5) ^ m) from
        Set.indicator_of_mem (show l < X ω by omega) _]
      push_cast
      rfl
  refine (lintegral_mono hle).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const,
    lintegral_tsum fun l => (measurable_const.indicator (hm l)).aemeasurable,
    ENNReal.ofReal_add (by positivity) (tsum_nonneg hn), mul_add,
    ENNReal.ofReal_tsum_of_nonneg hn hs, ← ENNReal.tsum_mul_left]
  refine add_le_add ((mul_le_mul_right hQ _).trans_eq (mul_comm _ _)) (tsum_le_tsum fun l => ?_)
  rw [lintegral_indicator_const (hm l), mul_left_comm C, ENNReal.ofReal_mul (by positivity),
    mul_left_comm p]
  exact mul_le_mul_right (h l) _

/-- The weights of a random set with short paths have all moments. -/
theorem exists_weight_moment (hC : 0 ≤ C) (hc : 0 < c) (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {D : Ω → Set Site} {p : ℝ≥0∞},
      IsRandom D → IsSparse Q D p C c → ∀ e : LatticeBond,
        ∫⁻ ω, ENNReal.ofReal (weight (D ω) e ^ k) ∂Q ≤ p * ENNReal.ofReal K := by
  obtain ⟨K₁, hK₁, h₁⟩ := exists_reach hC hc
  obtain ⟨K, hK, h⟩ := exists_moment (C := K₁) (c := c/4) (by linarith only [hK₁])
    (by positivity) (6 * k)
  refine ⟨3 ^ k * K, by positivity, fun {Ω _ Q D p} hD hs e => ?_⟩
  have hw (ω : Ω) : ENNReal.ofReal (weight (D ω) e ^ k) = ENNReal.ofReal (3 ^ k) *
      ENNReal.ofReal ((2 * (reach (D ω) e.1 : ℝ) + 5) ^ (6 * k)) := by
    rw [← ENNReal.ofReal_mul (by positivity), weight, mul_pow, ← pow_mul]
  simp only [hw]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity),
    mul_left_comm]
  exact mul_le_mul_right (h (hD.reach e.1) hs.univ_le (h₁ hs e.1).2) _

/-- Jensen's inequality for an infinite weighted sum. -/
theorem weighted_pow (w f : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑' j, w j * f j) ^ (n+1) ≤ (∑' j, w j) ^ n * ∑' j, w j * f j ^ (n+1) := by
  refine le_of_tendsto' ((ENNReal.continuous_pow (n+1)).tendsto _ |>.comp
    (CompleteLattice.summable (f := fun j => w j * f j)).hasSum) fun s => ?_
  have hp : (1:ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ n.zero_le
  have h0 : (((n+1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have h := ENNReal.inner_le_weight_mul_Lp_of_nonneg s hp w f
  have h1 := pow_le_pow_left₀ (zero_le) h (n+1)
  refine h1.trans ?_
  rw [mul_pow, ← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_mul_natCast, inv_mul_cancel₀ h0,
    ENNReal.rpow_one, show (1 - ((n+1 : ℕ):ℝ)⁻¹) * ((n+1 : ℕ):ℝ) = (n:ℝ) by
      rw [sub_mul, inv_mul_cancel₀ h0]; push_cast; ring, ENNReal.rpow_natCast]
  simp only [ENNReal.rpow_natCast]
  exact mul_le_mul (pow_le_pow_left₀ (zero_le) (sum_le_tsum s) n) (sum_le_tsum s)
    (zero_le) (zero_le)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain
end

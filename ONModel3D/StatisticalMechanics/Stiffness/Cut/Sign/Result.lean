module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Sign.Weight
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Sign.Far
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The random weight of the environment. It is the weighted sum of the
two-point functions between a unit cube and all other sites. It is translation
covariant, has all moments, and controls the covariance of every local reading
with every reading at a distance, continuity/scalar-variance/average.md, section 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Sign

open MeasureTheory
open Mark (Axes)
open Color (shade)
open Local (pairCovariance)
open scoped Classical ENNReal

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The random weight with exponent `q` of the distance. -/
def signWeight (β : ℝ) (E : Axes N) (q : ℕ) (x : Site) (η : SpinConfiguration N) : ℝ :=
  1 + ∑' y, Twist.weight y ^ (2 * q) * nearby β E 0 y fun z => η (x + z)

theorem measurable_signWeight (hβ : 0 ≤ β) (q : ℕ) (x : Site) :
    Measurable (signWeight β E q x) := by
  have h (y : Site) : Measurable fun η : SpinConfiguration N =>
      Twist.weight y ^ (2 * q) * nearby β E 0 y fun z => η (x + z) := by
    simp only [nearby_shift hβ]
    exact (Finset.measurable_sum _ fun u _ => measurable_pairCovariance hβ _ _).const_mul _
  exact (Measurable.tsum h).const_add 1

theorem isWeight_signWeight (hβ : 0 ≤ β) (hs : SignDecay β E ν) (q : ℕ) :
    IsWeight E ν (signWeight β E q) where
  measurable x := measurable_signWeight hβ q x
  one_le x η := le_add_of_nonneg_right (tsum_nonneg fun y =>
    mul_nonneg (pow_nonneg (Twist.weight_pos y).le _) (nearby_nonneg hβ 0 y _))
  covariant x η := by simp only [signWeight, zero_add]
  moment p := by
    by_cases hp : p = 0
    · subst hp
      simpa only [pow_zero] using integrable_const (1:ℝ)
    have h1 := (isRapid_nearby hβ hs 0).memLp_tsum (2 * q) hp
    have h2 : MemLp (signWeight β E q 0) p (shade E ν).toMeasure := by
      refine ((memLp_const 1).add h1).congr_norm
        (measurable_signWeight hβ q 0).aestronglyMeasurable (ae_of_all _ fun η => ?_)
      simp only [signWeight, zero_add, Pi.add_apply]
    refine (h2.integrable_norm_pow hp).congr (ae_of_all _ fun η => ?_)
    have h3 : 0 ≤ signWeight β E q 0 η := add_nonneg zero_le_one (tsum_nonneg fun y =>
      mul_nonneg (pow_nonneg (Twist.weight_pos y).le _) (nearby_nonneg hβ 0 y _))
    simp only [Real.norm_of_nonneg h3]

/-- The two-point functions between a unit cube and all sites beyond a distance. -/
theorem sum_le_signWeight (hβ : 0 ≤ β) {q r : ℕ} {x : Site} {η : SpinConfiguration N}
    (h : Summable fun y => Twist.weight y ^ (2 * q) * nearby β E x y η) {B : Finset Site}
    (hB : Disjoint B (cell x r)) :
    ∑ y ∈ B, ∑ u ∈ cell x 1, pairCovariance β 0 E η y u ≤
      (((r:ℝ) + 1) ^ (2 * q))⁻¹ * signWeight β E q x η := by
  have hr : (0:ℝ) < r + 1 := by positivity
  have hc (y : Site) : ∑ u ∈ cell x 1, pairCovariance β 0 E η y u = nearby β E x (y - x) η := by
    refine Finset.sum_nbij' (fun u => u - x) (fun u => x + u) (fun u hu => ?_) (fun u hu => ?_)
      (fun u _ => add_sub_cancel x u) (fun u _ => add_sub_cancel_left x u) fun u _ => ?_
    · exact mem_cell.mpr fun i => by simpa using mem_cell.mp hu i
    · exact mem_cell.mpr fun i => by simpa using mem_cell.mp hu i
    · rw [add_sub_cancel, add_sub_cancel, pairCovariance_comm]
  have hfar (y : Site) (hy : y ∈ B) : (r:ℝ) + 1 ≤ Twist.weight (y - x) := by
    have hn : y ∉ cell x r := Finset.disjoint_left.mp hB hy
    rw [mem_cell] at hn
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    have h1 := norm_le_pi_norm (y - x) i
    rw [Int.norm_eq_abs, Pi.sub_apply] at h1
    have h2 : (r:ℝ) < |((y i - x i : ℤ) : ℝ)| := by exact_mod_cast hi
    rw [Twist.weight]
    linarith
  have hpos (y : Site) : 0 ≤ Twist.weight y ^ (2 * q) * nearby β E x y η :=
    mul_nonneg (pow_nonneg (Twist.weight_pos y).le _) (nearby_nonneg hβ x y η)
  rw [← div_eq_inv_mul, le_div_iff₀ (pow_pos hr _), Finset.sum_mul]
  calc
    _ ≤ ∑ y ∈ B, Twist.weight (y - x) ^ (2 * q) * nearby β E x (y - x) η := by
      refine Finset.sum_le_sum fun y hy => ?_
      rw [hc, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le (hfar y hy) _)
        (nearby_nonneg hβ x _ η)
    _ = ∑ y ∈ B.map (Equiv.subRight x).toEmbedding,
        Twist.weight y ^ (2 * q) * nearby β E x y η := by
      rw [Finset.sum_map]
      rfl
    _ ≤ ∑' y, Twist.weight y ^ (2 * q) * nearby β E x y η :=
      h.sum_le_tsum _ fun y _ => hpos y
    _ ≤ signWeight β E q x η := by
      rw [signWeight]
      simp only [nearby_shift hβ]
      linarith

/-- The weight controls the covariance of a local reading with distant signs. -/
theorem hasSignWeight (hβ : 0 ≤ β) (hs : SignDecay β E ν) : HasSignWeight β E ν := by
  intro q
  refine ⟨signWeight β E q, isWeight_signWeight hβ hs q, 1, zero_le_one, ?_⟩
  have hsum : ∀ᵐ η ∂(shade E ν).toMeasure, ∀ x : Site,
      Summable fun y => Twist.weight y ^ (2 * q) * nearby β E x y η :=
    ae_all_iff.mpr fun x => (isRapid_nearby hβ hs x).ae_summable (2 * q)
  filter_upwards [hsum] with η hη x r B f g hf hB hg hC
  have hr : (0:ℝ) < r + 1 := by positivity
  have hK : 1 ≤ signWeight β E q x η := (isWeight_signWeight hβ hs q).one_le x η
  have h1 := abs_signCov_le_sqrt (E := E) (η := η) hβ hf hg hC
  have h2 := Real.sqrt_le_sqrt (sum_le_signWeight hβ (hη x) hB)
  have h3 : √((((r:ℝ) + 1) ^ (2 * q))⁻¹ * signWeight β E q x η) ≤
      ((r:ℝ) + 1) ^ (-(q:ℝ)) * signWeight β E q x η := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.rpow_nonneg hr.le _) (zero_le_one.trans hK), ?_⟩
    rw [Real.rpow_neg hr.le, Real.rpow_natCast, mul_pow, inv_pow, ← pow_mul, mul_comm q 2]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hK two_ne_zero)
      (inv_nonneg.mpr (pow_nonneg hr.le _))
  refine h1.trans ?_
  rw [one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h2.trans h3) (Real.sqrt_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Sign
end

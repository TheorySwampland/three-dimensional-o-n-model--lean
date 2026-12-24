module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Potential
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Empty
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Decay
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Row
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The source of the potential equation far from the given source. A mean sign
changes with a remote amplitude by a conditional covariance, so all moments of
the source decay like a stretched exponential in the distance,
continuity/scalar-variance/potential.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Directional (adjacent)
open Local (profile Decays pairCovariance)
open Mark (Axes)

variable {N : ℕ+} {β s : ℝ} {a : Site → ℝ} {Q : Finset Site} {g : Site → ℝ} {x y : Site}
  {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {C c : ℝ}

theorem dependsOn_torque (β s : ℝ) (a : Site → ℝ) (x : Site) :
    DependsOn (torque β s a x) (Local.star x : Set Site) := by
  intro ω ζ h
  have h1 (z : Site) (hz : z ∈ Local.star x) : ω z = ζ z := h z hz
  simp only [torque]
  rw [h1 x (Finset.mem_insert_self _ _),
    Finset.sum_congr rfl fun z hz => by rw [h1 z (Finset.mem_insert_of_mem hz)]]

/-- The response of a mean sign is a sum of conditional covariances. -/
theorem abs_response_le (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, a x ∈ Set.Icc (0:ℝ) 1) (x y : Site) :
    |response β s a x y| ≤ (s + 6 * β) * ∑ u ∈ Local.star x, covariance β s a u y := by
  have h0 := fun x => (ha x).1
  have hB (ω : Site → Bool) : |torque β s a x ω| ≤ s + 6 * β := by
    refine (abs_torque_le hβ hs h0 x ω).trans (add_le_add le_rfl ?_)
    rw [mul_comm 6 β]
    exact mul_le_mul_of_nonneg_left (sum_adjacent_le (fun x => (ha x).2) x) hβ
  have h := Local.abs_state_cov_le (J := Frozen.bond β a) (g := Frozen.site s a)
    (F := torque β s a x) (G := fun ω => sign (ω y)) (A := Local.star x) (D := {y})
    (Frozen.bond_nonneg hβ h0) (dependsOn_torque β s a x) hB
    (fun ω ζ h => congrArg sign (h y (by simp))) (fun ω => (Frozen.sign_abs _).le)
  rw [mul_one] at h
  simp only [Finset.sum_singleton] at h
  rw [response_eq, force_eq]
  refine le_trans (le_of_eq (congrArg abs ?_)) h
  refine congrArg₂ (· - ·) (integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)) ?_
  exact mul_comm _ _

theorem abs_pull_le (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, a x ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ y ∈ Q, |g y| ≤ 1) (x : Site) : |pull β s a Q g x| ≤ (if x ∈ Q then (1:ℝ) else 0) +
      (s + 6 * β) * ∑ j ∈ Q ×ˢ Local.star x, covariance β s a j.2 j.1 := by
  have hc (u y : Site) := covariance_nonneg hβ hs (fun x => (ha x).1) u y
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs with h
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hg x h)).trans (abs_magnet_le_one β s a x)
    · exact abs_zero.le
  · rw [Finset.sum_product, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (ha y).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (abs_response_le hβ hs ha x y)
    exact (mul_le_of_le_one_left (ha y).1 (hg y hy)).trans (ha y).2

/-- Moments of a sum of small numbers with summable weights. -/
theorem sum_pow_le {ι : Type*} (J : Finset ι) {z w : ι → ℝ} (hz : ∀ i ∈ J, z i ∈ Set.Icc (0:ℝ) 1)
    (hw : ∀ i ∈ J, 0 < w i) (n : ℕ) :
    (∑ i ∈ J, z i) ^ (n + 1) ≤ (∑ i ∈ J, w i) ^ n * ∑ i ∈ J, z i / w i ^ n := by
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · simp
  let T := ∑ i ∈ J, w i
  have hT : 0 < T := Finset.sum_pos hw hJ
  have h := Real.pow_arith_mean_le_arith_mean_pow J (fun i => w i / T) (fun i => T * (z i / w i))
    (fun i hi => (div_pos (hw i hi) hT).le) (by rw [← Finset.sum_div, div_self hT.ne'])
    (fun i hi => mul_nonneg hT.le (div_nonneg (hz i hi).1 (hw i hi).le)) (n + 1)
  have h1 : ∑ i ∈ J, w i / T * (T * (z i / w i)) = ∑ i ∈ J, z i :=
    Finset.sum_congr rfl fun i hi => by
      have := (hw i hi).ne'
      field_simp
  rw [h1] at h
  refine h.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hwi := hw i hi
  have h2 : w i / T * (T * (z i / w i)) ^ (n + 1) = T ^ n * (z i ^ (n + 1) / w i ^ n) := by
    rw [mul_pow, div_pow, pow_succ T, pow_succ (w i)]
    field_simp
  rw [h2]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (pow_pos hwi n).le)
    (pow_pos hT n).le
  exact pow_le_of_le_one (hz i hi).1 (hz i hi).2 (Nat.succ_ne_zero n)

theorem covariance_le_pair (hβ : 0 ≤ β) (E : Axes N) (σ : SpinConfiguration N) (x y : Site) :
    covariance β s (amplitude E.p σ) x y ≤ pairCovariance β s E σ x y :=
  le_add_of_nonneg_right (Frozen.signCovariance_nonneg hβ (amplitude_nonneg _ _) x y)

theorem measurable_covariance (hβ : 0 ≤ β) (s : ℝ) (u : Spin N) (x y : Site) :
    Measurable fun σ : SpinConfiguration N => covariance β s (amplitude u.val σ) x y :=
  (measurable_correlation hβ s u x y).sub ((measurable_magnet hβ s u x).mul (measurable_magnet hβ s u y))

theorem integrable_covariance (hβ : 0 ≤ β) (hs : 0 ≤ s) (u : Spin N) (x y : Site) :
    Integrable (fun σ => covariance β s (amplitude u.val σ) x y) ν.toMeasure := by
  refine Integrable.of_bound (measurable_covariance hβ s u x y).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun σ => ?_)
  rw [Real.norm_of_nonneg (covariance_nonneg hβ hs (amplitude_nonneg _ σ) x y)]
  exact covariance_le_one hβ hs (amplitude_nonneg _ σ) x y

/-- Moments of the sum of the conditional covariances between a site and a
distant set, uniformly in the set. -/
theorem covariance_sum_moment (h : Decays β s E ν C c) (hβ : 0 ≤ β) (hs : 0 ≤ s) (n : ℕ) :
    ∃ K c' : ℝ, 0 ≤ K ∧ 0 < c' ∧ ∀ (Q : Finset Site) (x : Site) (r : ℝ), 0 ≤ r →
      (∀ y ∈ Q, r ≤ dist x y) → ∫ σ, (∑ j ∈ Q ×ˢ Local.star x,
        covariance β s (amplitude E.p σ) j.2 j.1) ^ (n + 1) ∂ν.toMeasure ≤ K * profile c' r := by
  let c' : ℝ := c / (2 * (n + 1))
  have hc' : 0 < c' := div_pos h.rate (by positivity)
  let Z := ∑' z, Frozen.stretched c' z
  have hZ := Frozen.summable_stretched hc'
  have hZ0 : 0 ≤ Z := tsum_nonneg fun z => Frozen.stretched_nonneg c' z
  let w (j : Site × Site) : ℝ := profile c' (dist j.2 j.1)
  have hw (j : Site × Site) : 0 < w j := Local.profile_pos _ _
  have hw1 (j : Site × Site) : w j ≤ 1 := by
    refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc'.le (Real.rpow_nonneg dist_nonneg _)))
  have hwpow (j : Site × Site) : profile c (dist j.2 j.1) = w j ^ (2 * (n + 1)) := by
    simp only [w, profile]
    rw [← Real.exp_natCast_mul]
    refine congrArg Real.exp ?_
    simp only [c']
    push_cast
    have : (2 * ((n:ℝ) + 1)) ≠ 0 := by positivity
    field_simp
  have hT (Q : Finset Site) (x : Site) : ∑ j ∈ Q ×ˢ Local.star x, w j ≤ 7 * Z := by
    rw [Finset.sum_product_right]
    refine (Finset.sum_le_card_nsmul _ _ Z fun u _ => ?_).trans ?_
    · have h1 : ∑ y ∈ Q, w (y, u) = ∑ z ∈ Q.image fun y => y - u, Frozen.stretched c' z := by
        rw [Finset.sum_image fun y _ z _ hyz => sub_left_injective hyz]
        exact Finset.sum_congr rfl fun y _ => (Frozen.stretched_dist c' u y).symm
      rw [h1]
      exact hZ.sum_le_tsum _ fun z _ => Frozen.stretched_nonneg c' z
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Local.card_star x) hZ0
  let A := Real.exp (c' * 1 ^ (1/4 : ℝ))
  refine ⟨C * (7 * Z) ^ (n + 1) * A, c', mul_nonneg (mul_nonneg h.nonneg (by positivity))
    (Real.exp_pos _).le, hc', fun Q x r hr hQ => ?_⟩
  have hfar (j : Site × Site) (hj : j ∈ Q ×ˢ Local.star x) : w j ≤ A * profile c' r := by
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hj
    refine Local.profile_shift hc'.le hr dist_nonneg zero_le_one ((hQ _ h1).trans ?_)
    refine (dist_triangle x j.2 j.1).trans ?_
    rw [add_comm]
    exact add_le_add le_rfl (Local.dist_star h2)
  have hcov (σ : SpinConfiguration N) (j : Site × Site) :
      covariance β s (amplitude E.p σ) j.2 j.1 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨covariance_nonneg hβ hs (amplitude_nonneg _ σ) _ _,
      covariance_le_one hβ hs (amplitude_nonneg _ σ) _ _⟩
  have hi (j : Site × Site) : Integrable (fun σ => covariance β s (amplitude E.p σ) j.2 j.1)
      ν.toMeasure := integrable_covariance hβ hs (Local.axisP E) j.2 j.1
  have hmean (j : Site × Site) : ∫ σ, covariance β s (amplitude E.p σ) j.2 j.1 ∂ν.toMeasure ≤
      C * w j ^ (2 * (n + 1)) := by
    rw [← hwpow]
    exact (integral_mono (hi j) (Local.integrable_pairCovariance hβ s E ν _ _)
      fun σ => covariance_le_pair hβ E σ _ _).trans (h.bound _ _)
  have hstep : ∫ σ, (∑ j ∈ Q ×ˢ Local.star x, covariance β s (amplitude E.p σ) j.2 j.1) ^ (n + 1)
      ∂ν.toMeasure ≤ (∑ j ∈ Q ×ˢ Local.star x, w j) ^ n * ∑ j ∈ Q ×ˢ Local.star x, C * w j ^ 2 := by
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun σ =>
      pow_nonneg (Finset.sum_nonneg fun j _ => (hcov σ j).1) _)
      ((integrable_finsetSum _ fun j _ => (hi j).div_const (w j ^ n)).const_mul _)
      (Filter.Eventually.of_forall fun σ => sum_pow_le _ (fun j _ => hcov σ j)
        (fun j _ => hw j) n)).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun j _ => (hi j).div_const _]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_)
      (pow_nonneg (Finset.sum_nonneg fun j _ => (hw j).le) _)
    rw [integral_div, div_le_iff₀ (pow_pos (hw j) n), mul_assoc, ← pow_add]
    refine (hmean j).trans (mul_le_mul_of_nonneg_left ?_ h.nonneg)
    exact pow_le_pow_of_le_one (hw j).le (hw1 j) (by omega)
  refine hstep.trans ?_
  have hP := Local.profile_pos c' r
  have hAP : 0 ≤ A * profile c' r := mul_nonneg (Real.exp_pos _).le hP.le
  have h1 : ∑ j ∈ Q ×ˢ Local.star x, C * w j ^ 2 ≤ C * (A * profile c' r) * ∑ j ∈ Q ×ˢ Local.star x, w j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hfar j hj) (hw j).le) h.nonneg
  have hT0 : 0 ≤ ∑ j ∈ Q ×ˢ Local.star x, w j := Finset.sum_nonneg fun j _ => (hw j).le
  calc _ ≤ (∑ j ∈ Q ×ˢ Local.star x, w j) ^ n * (C * (A * profile c' r) * ∑ j ∈ Q ×ˢ Local.star x, w j) :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg hT0 _)
    _ = C * (A * profile c' r) * (∑ j ∈ Q ×ˢ Local.star x, w j) ^ (n + 1) := by ring
    _ ≤ C * (A * profile c' r) * (7 * Z) ^ (n + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT0 (hT Q x) _) (mul_nonneg h.nonneg hAP)
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end

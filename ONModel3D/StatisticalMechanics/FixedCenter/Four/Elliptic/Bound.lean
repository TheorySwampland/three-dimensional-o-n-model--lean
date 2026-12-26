module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic.Bump
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic.Commutator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Bounds on the commutator kernel. The difference of coefficients
absorbs the inverse radius in the derivative of the normalized bump. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic

open MeasureTheory Metric Filter
open scoped ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → (ι → ℝ) → ℝ}

private theorem D_normed (b : ContDiffBump (0 : ι → ℝ)) (i : ι) (x : ι → ℝ) :
    D i (b.normed volume) x = D i b x / ∫ y, b y := by
  have hd := ((c1 b.contDiff).differentiable one_ne_zero x).hasFDerivAt
  have he : b.normed volume = fun z => b z * (∫ y, b y)⁻¹ :=
    funext fun z => (b.normed_def z).trans (div_eq_mul_inv _ _)
  rw [he, D, D, (hd.mul_const _).fderiv, smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem D_core_bound (i : ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (z : ι → ℝ), z ∈ region ι n →
      ‖z‖ * |D i (core ι n) z| ≤ C / size ι n := by
  obtain ⟨M,hm,hd⟩ := exists_D_bump_bound i
  let T := (2:ℝ)^Module.finrank ℝ (ι → ℝ)
  have ht : 0 < T := by unfold T; positivity
  refine ⟨2 * M * T,by positivity,fun n z hz => ?_⟩
  let b := bump ι (scale n) (scale_pos n)
  have hv : 0 < size ι n := size_pos ι n
  have h1 : size ι n / T ≤ ∫ y, b y :=
    b.measure_closedBall_div_le_integral volume 2 le_rfl
  have h2 : 0 < ∫ y, b y := b.integral_pos
  have h3 : ‖z‖ ≤ 2 * scale n := by simpa [region] using hz
  change ‖z‖ * |D i (b.normed volume) z| ≤ _
  rw [D_normed, abs_div, abs_of_pos h2, ← mul_div_assoc]
  calc
    _ ≤ 2*M / (size ι n / T) := by
      refine div_le_div₀ (by positivity) ?_ (by positivity) h1
      have hs : scale n * |D i b z| ≤ M := hd _ _ z
      linarith only [mul_le_mul_of_nonneg_right h3 (abs_nonneg (D i b z)),hs]
    _ = _ := by rw [div_div_eq_mul_div]

theorem kernel_outside (A : ι → (ι → ℝ) → ℝ) (i : ι) (n : ℕ) (x : ι → ℝ)
    {z : ι → ℝ} (hz : z ∉ region ι n) : kernel A (core ι n) i x (x-z) = 0 := by
  rw [← core_tsupport] at hz
  simp only [kernel, sub_sub_cancel, D, fderiv_of_notMem_tsupport ℝ hz,
    image_eq_zero_of_notMem_tsupport hz, zero_apply, mul_zero, sub_zero]

private theorem local_bound (ha : ∀ i, ContDiff ℝ 1 (A i)) (i : ι)
    {K : Set (ι → ℝ)} (hk : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ∀ z ∈ ball (0 : ι → ℝ) 1,
      |A i (x-z) - A i x| ≤ M * ‖z‖ ∧ |D i (A i) (x-z)| ≤ M := by
  obtain ⟨R,hR⟩ := hk.isBounded.subset_closedBall 0
  let S := closedBall (0 : ι → ℝ) (R+1)
  obtain ⟨C,hc⟩ := (isCompact_closedBall 0 (R+1)).exists_bound_of_continuousOn
    ((ha i).continuous_fderiv one_ne_zero).continuousOn
  have hd (x) (hx : x ∈ S) : ‖fderiv ℝ (A i) x‖ ≤ |C| := (hc x hx).trans (le_abs_self C)
  refine ⟨|C|,abs_nonneg _,fun x hx z hz => ?_⟩
  have hx' : x ∈ S := closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one) (hR hx)
  have hz' : x-z ∈ S := by
    have hy : ‖x‖ ≤ R := by simpa using hR hx
    have ht : ‖z‖ < 1 := by simpa using hz
    simpa [S] using (norm_sub_le x z).trans (add_le_add hy ht.le)
  constructor
  · have he := (convex_closedBall (0 : ι → ℝ) (R+1)).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => (ha i).differentiable one_ne_zero y) hd hx' hz'
    rwa [Real.norm_eq_abs, norm_sub_rev, sub_sub_cancel] at he
  · have he := (fderiv ℝ (A i) (x-z)).le_of_opNorm_le (hd _ hz') (Pi.single i 1)
    simpa only [D, Real.norm_eq_abs, Pi.norm_single, abs_one, mul_one] using he

theorem kernel_bound (ha : ∀ i, ContDiff ℝ 1 (A i)) (i : ι)
    {K : Set (ι → ℝ)} (hk : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ x ∈ K, ∀ z ∈ region ι n,
      |kernel A (core ι n) i x (x-z)| ≤ C / size ι n := by
  obtain ⟨M,hm,hd⟩ := local_bound ha i hk
  obtain ⟨N,hn,he⟩ := D_core_bound i
  refine ⟨M*N + M*2^Module.finrank ℝ (ι → ℝ),by positivity,?_⟩
  filter_upwards [region_small ι zero_lt_one] with n hs x hx z hz
  obtain ⟨h1,h2⟩ := hd x hx z (hs hz)
  rw [kernel, sub_sub_cancel]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, add_div, mul_div_assoc, mul_div_assoc M]
  refine add_le_add ?_ (mul_le_mul h2 (core_bound n z) (abs_nonneg _) hm)
  refine (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (he n z hz) hm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic
end

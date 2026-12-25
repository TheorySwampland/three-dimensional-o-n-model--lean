module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Gaussian
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Feature

/-! Mixtures of exponential vectors and their pairings, section 2 of
research/critical-state/work/moderate.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {S : Type} (β : ℝ) (T : S → SpinSpace N)

/-- The Laplace transform of the law of `T`, read on the sphere. -/
def laplace [MeasurableSpace S] (ρ : Measure S) (T : S → SpinSpace N) (x : Spin N) : ℝ :=
  ∫ t, Real.exp ⟪x.val, T t⟫_ℝ ∂ρ

def center (x : Spin N) (t : S) : SpinSpace N := √β • x.val + (√β)⁻¹ • T t

/-- The mixture of the exponential vectors. -/
def blend [MeasurableSpace S] (ρ : Measure S) (β : ℝ) (T : S → SpinSpace N) (x : Spin N)
    (g : Fin N → ℝ) : ℝ := ∫ t, wave (center β T x t) g ∂ρ

/-- The radius of the centers. -/
def reach (β : ℝ) : ℝ := √β + (√β)⁻¹

variable {β T}

theorem inner_center_left (hβ : 0 < β) (x y : Spin N) (t : S) :
    ⟪center β T x t, √β • y.val⟫_ℝ = β * ⟪x.val, y.val⟫_ℝ + ⟪y.val, T t⟫_ℝ := by
  have h := (Real.sqrt_pos.mpr hβ).ne'
  simp only [center, inner_add_left, inner_smul_left, inner_smul_right, conj_trivial]
  rw [mul_add, ← mul_assoc, ← mul_assoc, Real.mul_self_sqrt hβ.le, mul_inv_cancel₀ h, one_mul,
    real_inner_comm (T t)]

theorem inner_center (hβ : 0 < β) (x y : Spin N) (t u : S) :
    ⟪center β T x t, center β T y u⟫_ℝ =
      β * ⟪x.val, y.val⟫_ℝ + ⟪y.val, T t⟫_ℝ + ⟪x.val, T u⟫_ℝ + β⁻¹ * ⟪T t, T u⟫_ℝ := by
  have h := (Real.sqrt_pos.mpr hβ).ne'
  rw [show center β T y u = √β • y.val + (√β)⁻¹ • T u from rfl, inner_add_right,
    inner_center_left hβ]
  simp only [center, inner_add_left, inner_smul_left, inner_smul_right, conj_trivial]
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ h, one_mul, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt hβ.le]
  ring

theorem integral_le_const [MeasurableSpace S] (ρ : Measure S) [IsProbabilityMeasure ρ]
    {f : S → ℝ} {C : ℝ} (h0 : ∀ t, 0 ≤ f t) (h : ∀ t, f t ≤ C) : ∫ t, f t ∂ρ ≤ C := by
  have h1 := norm_integral_le_of_norm_le_const (μ := ρ) (f := f) (C := C)
    (.of_forall fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 t)]; exact h t)
  rw [probReal_univ, mul_one] at h1
  exact (le_abs_self _).trans h1

variable (hT : ∀ t, ‖T t‖ ≤ 1)
include hT

theorem norm_center_le (x : Spin N) (t : S) : ‖center β T x t‖ ≤ reach β := by
  have h : ‖x.val‖ = 1 := by simp
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, h, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg β)]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg β))]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg β)) (hT t)

theorem inner_le_one (x : Spin N) (t : S) : ⟪x.val, T t⟫_ℝ ≤ 1 := by
  refine (real_inner_le_norm _ _).trans ?_
  rw [show ‖x.val‖ = 1 by simp, one_mul]
  exact hT t

theorem exp_center_le (hβ : 0 < β) (x y : Spin N) (t u : S) :
    Real.exp ⟪center β T x t, center β T y u⟫_ℝ ≤ Real.exp (2 + β⁻¹) * link β x y := by
  rw [link, ← Real.exp_add, inner_center hβ]
  have h1 := inner_le_one hT y t
  have h2 := inner_le_one hT x u
  have h3 : ⟪T t, T u⟫_ℝ ≤ 1 := (real_inner_le_norm _ _).trans
    ((mul_le_mul (hT t) (hT u) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have h4 := mul_le_mul_of_nonneg_left h3 (inv_pos.mpr hβ).le
  refine Real.exp_le_exp.mpr ?_
  linarith

variable [MeasurableSpace S] (ρ : Measure S) [IsProbabilityMeasure ρ] (hm : Measurable T)
include hm

omit hT in
theorem measurable_center : Measurable fun p : Spin N × S => center β T p.1 p.2 := by
  have h1 : Measurable fun p : Spin N × S => √β • p.1.val :=
    (continuous_subtypeVal.const_smul √β).measurable.comp measurable_fst
  have h2 : Measurable fun p : Spin N × S => (√β)⁻¹ • T p.2 :=
    (continuous_id.const_smul (√β)⁻¹).measurable.comp (hm.comp measurable_snd)
  exact h1.add h2

omit hT in
theorem measurable_wave_center : Measurable fun p : (Spin N × (Fin N → ℝ)) × S =>
    wave (center β T p.1.1 p.2) p.1.2 := by
  have h1 : Measurable fun p : (Spin N × (Fin N → ℝ)) × S => center β T p.1.1 p.2 :=
    (measurable_center (β := β) hm).comp (f := fun p : (Spin N × (Fin N → ℝ)) × S => (p.1.1, p.2))
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h2 : Measurable fun p : (Spin N × (Fin N → ℝ)) × S => p.1.2 :=
    measurable_snd.comp measurable_fst
  exact measurable_wave_comp h1 h2

omit hT in
theorem measurable_blend : Measurable (Function.uncurry (blend (N := N) ρ β T)) :=
  (measurable_wave_center (β := β) hm).stronglyMeasurable.integral_prod_right'.measurable

omit hT hm [IsProbabilityMeasure ρ] in
theorem blend_nonneg (x : Spin N) (g : Fin N → ℝ) : 0 ≤ blend ρ β T x g :=
  integral_nonneg fun _ => (wave_pos _ _).le

omit hm in
theorem blend_le (x : Spin N) (g : Fin N → ℝ) : blend ρ β T x g ≤ tower (reach β) g := by
  have h : ‖blend ρ β T x g‖ ≤ tower (reach β) g * ρ.real Set.univ :=
    norm_integral_le_of_norm_le_const (.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_pos (wave_pos _ _)]
      exact wave_le (norm_center_le hT x t) g)
  rw [probReal_univ, mul_one, Real.norm_eq_abs, abs_of_nonneg (blend_nonneg ρ x g)] at h
  exact h

/-- The pairing with a mixture is the mixture of the pairings. -/
theorem integral_blend_mul (x : Spin N) {G : (Fin N → ℝ) → ℝ} (hG : Measurable G) {r : ℝ}
    (hr : ∀ g, |G g| ≤ tower r g) :
    ∫ g, blend ρ β T x g * G g ∂noise N = ∫ t, ∫ g, wave (center β T x t) g * G g ∂noise N ∂ρ := by
  have hi : Integrable (fun p : (Fin N → ℝ) × S => wave (center β T x p.2) p.1 * G p.1)
      ((noise N).prod ρ) := by
    refine (((memLp_tower (reach β)).integrable_mul (memLp_tower r)).comp_fst ρ).mono'
      (((measurable_wave_center (β := β) hm).comp (f := fun p : (Fin N → ℝ) × S => ((x, p.1), p.2))
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).mul
        (hG.comp measurable_fst)).aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wave_pos _ _)]
    exact mul_le_mul (wave_le (norm_center_le hT x p.2) p.1) (hr p.1) (abs_nonneg _)
      (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  simp only [blend, ← integral_mul_const]
  exact integral_integral_swap hi

theorem blend_wave (hβ : 0 < β) (x y : Spin N) :
    ∫ g, blend ρ β T x g * wave (√β • y.val) g ∂noise N = laplace ρ T y * link β x y := by
  rw [integral_blend_mul hT ρ hm x (r := ‖√β • y.val‖)
    (measurable_wave _) fun g => by rw [abs_of_pos (wave_pos _ _)]; exact wave_le le_rfl g]
  simp only [integral_wave, inner_center_left hβ, laplace, link, ← integral_mul_const,
    Real.exp_add]
  exact integral_congr_ae (.of_forall fun t => mul_comm _ _)

omit hT hm [IsProbabilityMeasure ρ] in
theorem blend_blend_nonneg (x y : Spin N) :
    0 ≤ ∫ g, blend ρ β T x g * blend ρ β T y g ∂noise N :=
  integral_nonneg fun g => mul_nonneg (blend_nonneg ρ x g) (blend_nonneg ρ y g)

theorem blend_blend_le (hβ : 0 < β) (x y : Spin N) :
    ∫ g, blend ρ β T x g * blend ρ β T y g ∂noise N ≤ Real.exp (2 + β⁻¹) * link β x y := by
  have hc (y : Spin N) : Measurable (blend ρ β T y) :=
    (measurable_blend ρ (β := β) hm).of_uncurry_left
  rw [integral_blend_mul hT ρ hm x (r := reach β) (hc y) fun g => by
    rw [abs_of_nonneg (blend_nonneg ρ y g)]
    exact blend_le hT ρ y g]
  have hb (t : S) : ∫ g, wave (center β T x t) g * blend ρ β T y g ∂noise N ≤
      Real.exp (2 + β⁻¹) * link β x y := by
    simp only [mul_comm (wave _ _)]
    rw [integral_blend_mul hT ρ hm y (r := reach β)
      (measurable_wave _) fun g => by
        rw [abs_of_pos (wave_pos _ _)]
        exact wave_le (norm_center_le hT x t) g]
    simp only [integral_wave]
    refine integral_le_const ρ (fun _ => (Real.exp_pos _).le) fun u => ?_
    rw [real_inner_comm]
    exact exp_center_le hT hβ x y t u
  exact integral_le_const ρ (fun t => integral_nonneg fun g =>
    mul_nonneg (wave_pos _ _).le (blend_nonneg ρ y g)) hb

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination
end

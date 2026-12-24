module

public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Axes
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! The surface measure in two orthogonal axes. After both signs have been
forgotten, the angle in the plane is uniform in the first quadrant and
independent of the remaining components, continuity/scalar-variance/transport.md,
the first display. The proof averages over the reflections in the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark

open Function MeasureTheory Set
open LeeYang (prior)
open PhaseDiagram (rotateSpin rotateSpin_measurePreserving)
open scoped InnerProductSpace

variable {N : ℕ+}

namespace Axes

variable (E : Axes N)

/-- The unit vector at the angle `φ` in the plane of the axes. -/
def ray (φ : ℝ) : SpinSpace N := Real.cos φ • E.p + Real.sin φ • E.q

theorem p_ray (φ : ℝ) : ⟪E.p, E.ray φ⟫_ℝ = Real.cos φ := by
  simp only [ray, inner_add_right, real_inner_smul_right, E.inner_p, E.orthogonal]
  ring

theorem q_ray (φ : ℝ) : ⟪E.q, E.ray φ⟫_ℝ = Real.sin φ := by
  simp only [ray, inner_add_right, real_inner_smul_right, E.inner_q, E.inner_qp]
  ring

theorem ray_inner (φ : ℝ) (v : SpinSpace N) :
    ⟪E.ray φ, v⟫_ℝ = Real.cos φ * ⟪E.p, v⟫_ℝ + Real.sin φ * ⟪E.q, v⟫_ℝ := by
  simp only [ray, inner_add_left, real_inner_smul_left]

theorem norm_ray (φ : ℝ) : ‖E.ray φ‖ = 1 := by
  have h : ‖E.ray φ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, ray_inner, p_ray, q_ray]
    linear_combination Real.cos_sq_add_sin_sq φ
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

/-- Reflect a spin in the line orthogonal to a ray. -/
def swing (φ : ℝ) (u : Spin N) : Spin N := mirror (V := Unit) (E.ray φ) (fun _ => -1) (fun _ => u) ()

theorem swing_val (φ : ℝ) (u : Spin N) :
    (E.swing φ u).val = u.val - (2 * ⟪E.ray φ, u.val⟫_ℝ) • E.ray φ := by
  rw [swing, mirror_val (E.norm_ray φ)]
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  module

theorem p_swing (φ : ℝ) (u : Spin N) : ⟪E.p, (E.swing φ u).val⟫_ℝ =
    -(Real.cos (2 * φ) * ⟪E.p, u.val⟫_ℝ + Real.sin (2 * φ) * ⟪E.q, u.val⟫_ℝ) := by
  rw [swing_val, inner_sub_right, real_inner_smul_right, p_ray, ray_inner, Real.cos_two_mul,
    Real.sin_two_mul]
  ring

theorem q_swing (φ : ℝ) (u : Spin N) : ⟪E.q, (E.swing φ u).val⟫_ℝ =
    -(Real.sin (2 * φ) * ⟪E.p, u.val⟫_ℝ - Real.cos (2 * φ) * ⟪E.q, u.val⟫_ℝ) := by
  rw [swing_val, inner_sub_right, real_inner_smul_right, q_ray, ray_inner, Real.cos_two_mul,
    Real.sin_two_mul]
  linear_combination (-2 * ⟪E.q, u.val⟫_ℝ) * Real.sin_sq_add_cos_sq φ

theorem base_swing (φ : ℝ) (u : Spin N) : E.base (E.swing φ u).val = E.base u.val := by
  have h (c : ℝ) : E.base (u.val - c • E.ray φ) = E.base u.val := by
    simp only [base, inner_sub_right, real_inner_smul_right, p_ray, q_ray]
    simp only [ray]
    module
  rw [swing_val, h]

/-- The angle of a vector in the plane of the axes. -/
theorem exists_angle (v : SpinSpace N) : ∃ ψ : ℝ,
    E.radius v * Real.cos ψ = ⟪E.p, v⟫_ℝ ∧ E.radius v * Real.sin ψ = ⟪E.q, v⟫_ℝ := by
  let z : ℂ := ⟨⟪E.p, v⟫_ℝ, ⟪E.q, v⟫_ℝ⟩
  have hz : ‖z‖ = E.radius v := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    rfl
  exact ⟨z.arg, by rw [← hz]; exact Complex.norm_mul_cos_arg z,
    by rw [← hz]; exact Complex.norm_mul_sin_arg z⟩

theorem fold_swing (u : Spin N) : ∃ ψ : ℝ, ∀ φ : ℝ,
    E.fold (E.swing φ u) = E.fold (E.point u (2 * φ - ψ)) := by
  obtain ⟨ψ, h1, h2⟩ := E.exists_angle u.val
  refine ⟨ψ, fun φ => E.fold_eq_of ?_ ?_ ?_⟩
  · rw [base_swing]
    exact (E.base_join _ _ _).symm
  · have h : ⟪E.p, (E.point u (2 * φ - ψ)).val⟫_ℝ = E.radius u.val * Real.cos (2 * φ - ψ) :=
      E.p_join _ _ _
    rw [h, p_swing, abs_neg, Real.cos_sub]
    congr 1
    linear_combination -Real.cos (2 * φ) * h1 - Real.sin (2 * φ) * h2
  · have h : ⟪E.q, (E.point u (2 * φ - ψ)).val⟫_ℝ = E.radius u.val * Real.sin (2 * φ - ψ) :=
      E.q_join _ _ _
    rw [h, q_swing, abs_neg, Real.sin_sub]
    congr 1
    linear_combination -Real.sin (2 * φ) * h1 + Real.cos (2 * φ) * h2

theorem fold_periodic (u : Spin N) : Periodic (fun t => E.fold (E.point u t)) Real.pi := by
  intro t
  have hp (t : ℝ) : ⟪E.p, (E.point u t).val⟫_ℝ = E.radius u.val * Real.cos t := E.p_join _ _ _
  have hq (t : ℝ) : ⟪E.q, (E.point u t).val⟫_ℝ = E.radius u.val * Real.sin t := E.q_join _ _ _
  refine E.fold_eq_of ((E.base_join _ _ _).trans (E.base_join _ _ _).symm) ?_ ?_
  · rw [hp, hp, Real.cos_add_pi, mul_neg, abs_neg]
  · rw [hq, hq, Real.sin_add_pi, mul_neg, abs_neg]

theorem fold_reflect (u : Spin N) (t : ℝ) :
    E.fold (E.point u (Real.pi - t)) = E.fold (E.point u t) := by
  have hp (t : ℝ) : ⟪E.p, (E.point u t).val⟫_ℝ = E.radius u.val * Real.cos t := E.p_join _ _ _
  have hq (t : ℝ) : ⟪E.q, (E.point u t).val⟫_ℝ = E.radius u.val * Real.sin t := E.q_join _ _ _
  refine E.fold_eq_of ((E.base_join _ _ _).trans (E.base_join _ _ _).symm) ?_ ?_
  · rw [hp, hp, Real.cos_pi_sub, mul_neg, abs_neg]
  · rw [hq, hq, Real.sin_pi_sub]

/-- The average over the reflections of one spin. -/
theorem integral_swing (u : Spin N) {f : Spin N → ℝ} (hf : Continuous f) :
    ∫ φ, f (E.fold (E.swing φ u)) ∂quarter = ∫ t, f (E.point u t) ∂quarter := by
  let h (t : ℝ) : ℝ := f (E.fold (E.point u t))
  have ch : Continuous h := hf.comp (E.continuous_fold.comp (E.continuous_angle u))
  obtain ⟨ψ, hψ⟩ := E.fold_swing u
  have hper : Periodic h Real.pi := fun t => congrArg f (E.fold_periodic u t)
  have i1 : ∫ φ in (0:ℝ)..Real.pi / 2, h (2 * φ - ψ) = 2⁻¹ * ∫ t in (0:ℝ)..Real.pi, h t := by
    have e := intervalIntegral.integral_comp_mul_sub (a := 0) (b := Real.pi / 2) h
      (two_ne_zero (α := ℝ)) ψ
    have e2 := hper.intervalIntegral_add_eq (-ψ) 0
    rw [e, smul_eq_mul, show 2 * 0 - ψ = -ψ by ring,
      show 2 * (Real.pi / 2) - ψ = -ψ + Real.pi by ring, e2, zero_add]
  have i2 : ∫ t in (0:ℝ)..Real.pi, h t = 2 * ∫ t in (0:ℝ)..Real.pi / 2, h t := by
    have e1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (f := h)
      (ch.intervalIntegrable 0 (Real.pi / 2)) (ch.intervalIntegrable (Real.pi / 2) Real.pi)
    have e2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi / 2) h Real.pi
    have e3 : (fun t => h (Real.pi - t)) = h := funext fun t => congrArg f (E.fold_reflect u t)
    rw [e3, sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at e2
    rw [← e1, ← e2]
    ring
  have i3 : ∫ t in (0:ℝ)..Real.pi / 2, f (E.point u t) = ∫ t in (0:ℝ)..Real.pi / 2, h t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by positivity)] at ht
    exact congrArg f (E.fold_point u ht).symm
  rw [integral_quarter, integral_quarter, i3]
  simp only [hψ]
  change 2 / Real.pi * ∫ φ in (0:ℝ)..Real.pi / 2, h (2 * φ - ψ) = _
  rw [i1, i2]
  ring

theorem continuous_swing : Continuous fun x : Spin N × ℝ => E.swing x.2 x.1 := by
  have h : Continuous fun x : Spin N × ℝ => x.1.val - (2 * ⟪E.ray x.2, x.1.val⟫_ℝ) • E.ray x.2 := by
    have h1 : Continuous fun x : Spin N × ℝ => x.1.val := continuous_subtypeVal.comp continuous_fst
    have h2 : Continuous fun x : Spin N × ℝ => E.ray x.2 := by
      unfold ray
      fun_prop
    exact h1.sub ((continuous_const.mul (h2.inner (𝕜 := ℝ) h1)).smul h2)
  rw [continuous_induced_rng]
  exact h.congr fun x => (E.swing_val x.2 x.1).symm

theorem integrable_bounded {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {g : X → Spin N} {f : Spin N → ℝ}
    (hf : Continuous f) (hm : AEStronglyMeasurable (fun x => f (g x)) μ) :
    Integrable (fun x => f (g x)) μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hm C (Filter.Eventually.of_forall fun x => hC _ (mem_univ _))

/-- The spin with forgotten signs has a uniform independent angle. -/
theorem integral_fold {f : Spin N → ℝ} (hf : Continuous f) :
    ∫ u, f (E.fold u) ∂sphereLaw N = ∫ u, ∫ t, f (E.point u t) ∂quarter ∂sphereLaw N := by
  have h1 (φ : ℝ) : ∫ u, f (E.fold (E.swing φ u)) ∂sphereLaw N = ∫ u, f (E.fold u) ∂sphereLaw N := by
    let U := rotateSpin (if (-1 : ℤˣ) = 1 then .refl ℝ _ else (ℝ ∙ E.ray φ)ᗮ.reflection)
    exact (rotateSpin_measurePreserving (N := N) _).integral_comp U.measurableEmbedding
      fun u => f (E.fold u)
  have hc : Continuous fun x : Spin N × ℝ => f (E.fold (E.swing x.2 x.1)) :=
    hf.comp (E.continuous_fold.comp E.continuous_swing)
  have h2 : ∫ u, f (E.fold u) ∂sphereLaw N =
      ∫ φ, ∫ u, f (E.fold (E.swing φ u)) ∂sphereLaw N ∂quarter := by
    simp only [h1, integral_const, probReal_univ, one_smul]
  rw [h2, ← integral_integral_swap]
  · exact integral_congr_ae (Filter.Eventually.of_forall fun u => E.integral_swing u hf)
  · exact integrable_bounded (g := fun x : Spin N × ℝ => E.fold (E.swing x.2 x.1))
      hf hc.aestronglyMeasurable

/-- The same statement for the laws. -/
theorem map_fold : (sphereLaw N).map E.fold =
    ((sphereLaw N).prod quarter).map fun x => E.point x.1 x.2 := by
  have h1 := E.continuous_fold.measurable
  have h2 := E.continuous_point.measurable
  have := Measure.isFiniteMeasure_map (sphereLaw N) E.fold
  have := Measure.isFiniteMeasure_map ((sphereLaw N).prod quarter) fun x => E.point x.1 x.2
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map h1.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map h2.aemeasurable f.continuous.aestronglyMeasurable, E.integral_fold f.continuous]
  refine (integral_prod _ (integrable_bounded
    (g := fun x : Spin N × ℝ => E.point x.1 x.2) f.continuous ?_)).symm
  exact (f.continuous.comp E.continuous_point).aestronglyMeasurable

end Axes

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark
end

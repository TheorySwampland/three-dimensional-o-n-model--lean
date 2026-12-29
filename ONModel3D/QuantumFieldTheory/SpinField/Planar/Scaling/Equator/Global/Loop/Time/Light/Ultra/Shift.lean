module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Smooth
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Arc.Shift

/-! # Continuous orbits and real shifts of heat-regularized sections -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra.Flow

open Complex

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]

/-- The closed span of the positive-time heat images has continuous orbits on
the closed upper half-plane. -/
theorem regular_stable (D : Flow E) (U : Ultrafilter ι) : D.regular U ≤ D.stable U := by
  apply D.regular_le_stable U
  intro t ht x
  exact D.continuous_seed_of_bound U t ht x fun i _ _ hz hw =>
    Arc.interior_bound (D.entire i) (D.bound i) ht hz hw

/-- A fixed positive heat time gives a real-time shift bound uniform in the layer. -/
theorem shift (D : Flow E) (t : ℝ) (ht : 0 < t) (x : sections E) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i (s : ℝ),
      ‖D.T i (-(s:ℂ)) ((act (D.time (t*I)) x).val i) - (act (D.time (t*I)) x).val i‖ ≤
        M*|s| := by
  obtain ⟨C,hC⟩ := x.property
  have hcoef : 0 ≤ (2:ℝ)/t := div_nonneg zero_le_two ht.le
  refine ⟨(2/t)*max C 0,mul_nonneg hcoef (le_max_right _ _),fun i s => ?_⟩
  have him : ((t:ℂ)*I).im = t := by simp
  have hp : 0 ≤ ((t:ℂ)*I).im := by simpa only [him] using ht.le
  have hi : (-(s:ℂ)+(t:ℂ)*I).im = t := by simp [him]
  have hb := Arc.interior_bound (D.entire i) (D.bound i) ht hi.ge him.ge
  rw [add_sub_cancel_right, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hb
  rw [act_apply,D.time_apply hp]
  rw [← mul_apply_eq_comp,← D.sum,← sub_apply]
  calc
    _ ≤ ‖D.T i (-(s:ℂ)+(t:ℂ)*I) - D.T i ((t:ℂ)*I)‖ * ‖x.val i‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ ((2/t)*|s|)*max C 0 :=
      mul_le_mul hb ((hC i).trans (le_max_left _ _)) (norm_nonneg _)
        (mul_nonneg hcoef (abs_nonneg _))
    _ = _ := mul_right_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra.Flow

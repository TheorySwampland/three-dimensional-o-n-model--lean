module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Tame.Compare

/-! Projected magnetic exponentials and their normalized vectors.
The projection can only decrease the mean square comparison bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory Real
open Recovery.Plane (space project)

variable {Q : FieldLaw 2} {X Y : Field 2 → ℝ} {A σ : ℝ}

/-- Project the exponential to time zero. -/
def expVector (h : MemLp (fun w => exp (X w)) 2 Q.toMeasure) : space Q :=
  project Q (lift h)

/-- The corresponding normalized source. -/
def fieldSource (h : MemLp (fun w => exp (X w)) 2 Q.toMeasure) : space Q :=
  ((‖expVector h‖⁻¹ : ℝ) : ℂ) • expVector h

theorem expVector_congr (hx : MemLp (fun w => exp (X w)) 2 Q.toMeasure)
    (hy : MemLp (fun w => exp (Y w)) 2 Q.toMeasure) (he : X =ᵐ[Q.toMeasure] Y) :
    expVector hx = expVector hy := by
  refine congrArg (project Q) (Lp.ext ?_)
  filter_upwards [lift_ae hx,lift_ae hy,he] with w hw hw' hw''
  rw [hw,hw',hw'']

theorem fieldSource_congr (hx : MemLp (fun w => exp (X w)) 2 Q.toMeasure)
    (hy : MemLp (fun w => exp (Y w)) 2 Q.toMeasure) (he : X =ᵐ[Q.toMeasure] Y) :
    fieldSource hx = fieldSource hy := by
  rw [fieldSource,fieldSource,expVector_congr hx hy he]

theorem fieldSource_norm (h : MemLp (fun w => exp (X w)) 2 Q.toMeasure)
    (hp : 0 < ‖expVector h‖) : ‖fieldSource h‖ = 1 := by
  rw [fieldSource,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    inv_mul_cancel₀ hp.ne']

theorem norm_sq_sub_eq (U V : Lp ℝ 2 Q.toMeasure) :
    ‖U - V‖^2 = ∫ w, (U w - V w)^2 ∂Q.toMeasure := by
  rw [norm_sq_eq]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub U V] with w hw
  rw [hw,Pi.sub_apply]

theorem expVector_compare {U V : Lp ℝ 2 Q.toMeasure}
    (hx : MemLp (fun w => exp (U w)) 2 Q.toMeasure)
    (hy : MemLp (fun w => exp (V w)) 2 Q.toMeasure)
    (hσ : 0 < σ) (hU : Tame Q.toMeasure rate σ U) (hV : Tame Q.toMeasure rate σ V)
    (hA : 0 < A) (hb : ‖U - V‖ ≤ A) :
    ‖expVector hx - expVector hy‖^2 ≤ 4 * A * exp (4 * (σ^2/(2*rate))) := by
  rw [expVector,expVector,← map_sub,lift_sub]
  refine (project_norm_le _).trans
    (Tame.compare rate_pos hσ hU hV ((Lp.memLp U).sub (Lp.memLp V)) hA ?_)
  rw [← norm_sq_sub_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
end

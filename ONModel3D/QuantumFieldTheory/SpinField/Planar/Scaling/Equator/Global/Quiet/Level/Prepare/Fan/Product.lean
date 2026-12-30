module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Fan.Stations
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Fan.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Ray.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Word.Trace
import Mathlib.Tactic.Positivity

/-! The clipped exponential of a finite angular sum is a word of
bounded functions of the true time-zero traces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Fan

open Critical MeasureTheory Real
open Recovery.Plane (space project vacuum)
open UniqueCFT.Modular

variable {Q : FieldLaw 2} {N : ℕ} {s σ l k : ℝ}
    (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    {Y : Fin N → Lp ℝ 2 Q.toMeasure}

/-- A reading at each of the prescribed angles. -/
def rotated (s : ℝ) (Y : Fin N → Lp ℝ 2 Q.toMeasure) (i : Fin N) : Lp ℝ 2 Q.toMeasure :=
  Lp.compMeasurePreserving _ (ht (angle s i)) (Y i)

theorem rotated_tame (s : ℝ) (hY : ∀ i, Tame Q.toMeasure rate σ (Y i)) (i : Fin N) :
    Tame Q.toMeasure rate σ (rotated ht s Y i) :=
  ((hY i).comp (ht (angle s i))).congr (Lp.coeFn_compMeasurePreserving (Y i) (ht (angle s i))).symm

/-- Exponentiate each clipped reading before rotation. -/
def factors (l : ℝ) (Y : Fin N → Lp ℝ 2 Q.toMeasure) (i : Fin N) (w : Field 2) : ℝ :=
  exp (π/N * min (Y i w) l)

theorem product_ae (hl : 0 ≤ l) (s : ℝ) (Y : Fin N → Lp ℝ 2 Q.toMeasure) :
    angleProduct (factors l Y) (stations N s) =ᵐ[Q.toMeasure]
      fun w => exp (total (fun i => cap hl (rotated ht s Y i)) w) := by
  have he (i : Fin N) : ⇑(cap hl (rotated ht s Y i)) =ᵐ[Q.toMeasure]
      fun w => min (Y i (tiltField (angle s i) w)) l :=
    (cap_ae hl _).trans ((Lp.coeFn_compMeasurePreserving (Y i) (ht _)).fun_comp (fun x => min x l))
  filter_upwards [ae_all_iff.mpr he,total_ae (fun i => cap hl (rotated ht s Y i))] with w h₁ h₂
  rw [angleProduct,stations,List.map_ofFn,List.prod_ofFn,h₂,Finset.mul_sum,exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [h₁ i]
  rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {j : space Q →ₗᵢ[ℂ] H}

theorem factors_action (hN : 0 < N) (l : ℝ) (hY : ∀ i, RayAction M j (Y i)) (i : Fin N) :
    TraceAction M j (exp (π/N * l)) (factors l Y i) := by
  have hp : 0 < π/N := by positivity
  refine hY i (f := fun x => exp (π/N * min x l)) (k := π/N * exp (π/N*l))
    (continuous_const.mul (continuous_id.min continuous_const)).rexp
    (by positivity) (exp_pos _) (Tame.bounded_lipschitz hp l) fun x => ?_
  rw [abs_exp]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) hp.le)

theorem projection_eq (hl : 0 ≤ l)
    (h : ∀ i, TraceAction M j (exp (π/N * l)) (factors l Y i))
    (hw : MemLp (fun w => exp (total (fun i => cap hl (rotated ht s Y i)) w)) 2 Q.toMeasure) :
    traceWord h (stations N s) = j (expVector hw) := by
  refine congrArg j (congrArg (project Q) (Lp.ext ?_))
  filter_upwards [lift_ae (angleProduct_mem h (stations N s)),lift_ae hw,product_ae ht hl s Y]
    with w h₁ h₂ h₃
  rw [h₁,h₂,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Fan
end

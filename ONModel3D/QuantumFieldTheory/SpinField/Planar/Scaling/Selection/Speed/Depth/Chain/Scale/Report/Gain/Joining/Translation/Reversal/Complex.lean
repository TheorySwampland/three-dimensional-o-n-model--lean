module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Dependent
import Mathlib.Tactic.Positivity

/-! The real multilinear reading agrees exactly on embedded inputs, with a factor two for each complex slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


open Acceleration.Scalar

variable {n : ℕ} {E : Fin n → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

variable (f : ContinuousMultilinearMap ℝ E ℝ)

def extend : ContinuousMultilinearMap ℂ (fun i => Hull (E i)) ℂ :=
  (complexify (Complex.ofRealCLM.compContinuousMultilinearMap f)).choose

theorem extend_norm : ‖extend f‖ ≤ 2^n * ‖f‖ := by
  have h : ‖Complex.ofRealCLM‖ ≤ 1 := Complex.ofRealCLM.opNorm_le_bound zero_le_one fun x => by
    change ‖(x:ℂ)‖ ≤ 1 * ‖x‖
    rw [Complex.norm_real,one_mul]
  refine (complexify (Complex.ofRealCLM.compContinuousMultilinearMap f)).choose_spec.1.trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) h)

theorem extend_real (x : ∀ i, E i) :
    extend f (fun i => embed _ (x i)) = ↑(f x) :=
  (complexify (Complex.ofRealCLM.compContinuousMultilinearMap f)).choose_spec.2 x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end

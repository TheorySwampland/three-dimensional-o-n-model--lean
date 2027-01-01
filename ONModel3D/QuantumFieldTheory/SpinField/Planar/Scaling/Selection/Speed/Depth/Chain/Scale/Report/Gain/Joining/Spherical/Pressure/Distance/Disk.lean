module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Error
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cauchy estimates for each exact registration size have the
same inverse-radius factors and retain exponential decay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance


open Reference Finset Real
open scoped Classical
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {R M : ℝ}

def cost (R M : ℝ) := 2*(2*M/R)/R

theorem disk {f : E → F} {k : ℕ} {x : E}
    (hr : 0 < R) (h : Cauchy.Disk f (5*R) (exp (-(k:ℝ))*M)) (hx : ‖x‖ ≤ R) :
    ‖fderiv ℂ f x - fderiv ℂ f 0‖ ≤ exp (-(k:ℝ)) * (cost R M * ‖x‖) := by
  have hc : Cauchy.Disk f ((R+R)+R) (exp (-(k:ℝ))*M) :=
    ⟨h.nonneg,fun z hz => h.analytic z (by linarith),fun z hz => h.bound z (by linarith)⟩
  refine ((hc.shrink hr).lipschitz hr hx (by simpa using hr.le)).trans_eq ?_
  rw [sub_zero,cost]
  ring

def geometric := (1-exp (-(1:ℝ)/2))⁻¹

theorem geometric_bound (T : Finset ℕ) : ∑ k ∈ T, exp (-(k:ℝ)/2) ≤ geometric := by
  have he : exp (-(1:ℝ)/2) < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hn := (exp_pos (-(1:ℝ)/2)).le
  rw [geometric,← tsum_geometric_of_lt_one hn he]
  refine le_trans ?_ ((summable_geometric_of_lt_one hn he).sum_le_tsum T
    (fun n _ => pow_nonneg hn n))
  refine sum_le_sum fun k _ => le_of_eq ?_
  rw [← Real.exp_natCast_mul]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end

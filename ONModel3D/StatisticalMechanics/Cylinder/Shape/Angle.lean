module

public import ONModel3D.StatisticalMechanics.Cylinder.Laplace.Asymptotic
import Mathlib.Tactic

/-! The large field endpoint for averaging the direction of a single spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}
open MeasureTheory

def Phi (N : ℕ+) (u : ℝ) := ∫ x : Spin N, Real.exp (u * x.val 0) ∂sphereLaw N

theorem Phi_eq (N : ℕ+) (u : ℝ) : Phi N u = Real.exp u * Laplace.b N u := by
  unfold Phi Laplace.b
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Laplace.angular_north, ← Real.exp_add]
  congr 1
  ring

theorem Phi_pos (N : ℕ+) (u : ℝ) : 0 < Phi N u :=
  (Phi_eq N u).symm ▸ mul_pos (Real.exp_pos _) (Laplace.b_pos N u)

theorem log_Phi_limit (N : ℕ+) :
    Tendsto (fun u => Real.log (Phi N u) -
      (u - d N * Real.log u + Real.log (cN N))) atTop (𝓝 0) := by
  have h := ((Laplace.asymptotic N).log (cN_pos N).ne').sub_const (Real.log (cN N))
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [Phi_eq, Real.log_mul (by positivity) (Laplace.b_pos N u).ne', Real.log_rpow hu,
    Real.log_mul (Real.exp_ne_zero _) (Laplace.b_pos N u).ne', Real.log_exp]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end

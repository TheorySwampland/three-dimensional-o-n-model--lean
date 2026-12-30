module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Power.Character
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.Ring

/-! The same formal normalization adjusts both colors and tends
to one at the physical base point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Power

open Filter MvPowerSeries
open scoped Topology

variable {σ : Type} (t : MvPowerSeries σ ℝ)

def inverseRoot := lift t (fun y => y^(-(1/2):ℝ))

theorem inverseRoot_at (ht : constantCoeff t = 1) : constantCoeff (inverseRoot t) = 1 := by
  rw [inverseRoot,initial,ht,Real.one_rpow]

theorem normalized (ht : 0 < constantCoeff t) : inverseRoot t ^ 2 * t = 1 := by
  let f := fun y : ℝ => y^(-(1/2):ℝ)
  have hf : AnalyticAt ℝ f (constantCoeff t) := by
    have ha : AnalyticAt ℝ (fun y => Real.exp (Real.log y * (-(1/2):ℝ))) (constantCoeff t) :=
      ((analyticAt_log ht).mul analyticAt_const).rexp'
    exact ha.congr (by
      filter_upwards [lt_mem_nhds ht] with x hx
      exact (Real.rpow_def_of_pos hx _).symm)
  have h : (fun y => (f y*f y)*y) =ᶠ[𝓝 (constantCoeff t)] (fun _ => (1:ℝ)) := by
    filter_upwards [lt_mem_nhds ht] with x hx
    change x^(-(1/2):ℝ)*x^(-(1/2):ℝ)*x = 1
    rw [← Real.rpow_add hx,show (-(1/2):ℝ) + -(1/2) = -1 by ring,
      Real.rpow_neg_one,inv_mul_cancel₀ hx.ne']
  have hc := congr t h
  rw [mul t (hf.mul hf) (f := fun y => f y*f y) (g := fun y => y) analyticAt_id,
    mul t hf hf,identity,of_const,map_one] at hc
  rw [sq]
  exact hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Power
end

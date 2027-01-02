module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Extend
import Mathlib.Tactic.Positivity

/-! An ancestor of scale R can cover all its active descendants at every radius between cR and CR. The spherical area price is independent of the number of descendants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch

open Filter MeasureTheory Set Metric
open scoped Classical
variable {ι σ : Type} [Fintype ι] [Fintype σ]
    {p : ι → Space} {a : ι → ℝ} {q : σ → Space} {s : σ → ℝ}
    {c C R D r : ℝ} {z : Space}
set_option maxHeartbeats 900000

def patch (c C R : ℝ) (z : Space) (r : ℝ) :=
  if c*R ≤ r ∧ r ≤ C*R then ball z (2*C*R) else ∅

def weight (c C R : ℝ) (r : ℝ) :=
  (Ioc 0 (C*R)).indicator (fun _ => outerCost * (2*C*R)^3 / (c*R)^4) r

theorem ball_bound (hz : ‖z‖ = 1) (hr : 0 < r) :
    area.real (ball z r) ≤ outerCost*r^3 := by
  refine le_trans ?_ (mass_upper (ι := Unit) (p := fun _ => z) (a := fun _ => r)
    hz (fun _ => by rw [dist_self]; exact hr.le) hr)
  exact measureReal_mono fun _ h => mem_iUnion.mpr ⟨(),le_rfl,h⟩

theorem weight_nonneg (hC : 0 < C) (hR : 0 < R) (c r : ℝ) :
    0 ≤ weight c C R r := by
  unfold weight
  exact Set.indicator_nonneg
    (fun _ _ => div_nonneg (mul_nonneg outerCost_pos.le (by positivity)) (by positivity)) _

theorem density_patch (hz : ‖z‖ = 1) (hc : 0 < c) (hC : 0 < C) (hR : 0 < R) (hr : 0 < r) :
    area.real (patch c C R z r) / r^4 ≤ weight c C R r := by
  unfold patch
  split
  next h =>
    rw [weight,indicator_of_mem (mem_Ioc.mpr ⟨hr,h.2⟩)]
    exact div_le_div₀ (mul_nonneg outerCost_pos.le (by positivity))
      (ball_bound hz (by positivity)) (by positivity) (pow_le_pow_left₀ (by positivity) h.1 _)
  simp only [measureReal_empty,zero_div]
  exact weight_nonneg hC hR c r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch
end

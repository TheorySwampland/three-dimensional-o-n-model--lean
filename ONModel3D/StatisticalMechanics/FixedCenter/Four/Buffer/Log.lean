module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer.Weighted
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer.LogPower

/-! Absolute log powers for both coordinates, multiplied by the
same one-edge majorant that occurs in the angular insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer

open MeasureTheory Window

variable {β Δ : ℝ} {m : ℕ}

theorem weighted_center_log (hβ : 0 < β) (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ threshold β)
    (l : Bool) (n : ℕ) :
    Integrable (fun x => bound β x * |Real.log ‖x.1 l‖|^n) (law β m Δ) ∧
    (∫ x, bound β x * |Real.log ‖x.1 l‖|^n ∂law β m Δ) ≤
      weighted β (logMoment β (n*2)) := by
  refine weighted_bound hβ hΔ hm
    ((center_preserving β m Δ l).measurable.norm.log.abs.pow_const n)
    (fun _ => by positivity) ?_
  simpa only [pow_mul] using center_log m Δ hβ l (n*2)

theorem weighted_leaf_log (hβ : 0 < β) (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ threshold β)
    (i : Arm) (j : Fin m) (n : ℕ) :
    Integrable (fun x => bound β x * |Real.log ‖x.2 i j‖|^n) (law β m Δ) ∧
    (∫ x, bound β x * |Real.log ‖x.2 i j‖|^n ∂law β m Δ) ≤
      weighted β (logMoment β (n*2)) := by
  refine weighted_bound hβ hΔ hm
    ((leaf_preserving β hΔ i j).measurable.norm.log.abs.pow_const n)
    (fun _ => by positivity) ?_
  simpa only [pow_mul] using leaf_log hβ hΔ hm i j (n*2)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer
end

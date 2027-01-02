module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite.Expense
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-! A positive root of the score simultaneously controls the tested powers and the conditional moment of the old potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite

open Finset UniqueCFT.Report PowerSeries
open Meet.Taylor (response series partition)
open WordJet (read)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)

variable {X : Type} [Fintype X] {p q : Law X} {H V f : X → ℝ}
    {d I n i : ℕ} {w ε : ℝ}

theorem pointwise (p q : Law X) (H V f : X → ℝ) (hI : 0 < I) (hd : 1 ≤ d) (he : 0 < ε) :
    ∃ w ≥ ε, w^I = score d I p q H V f ε ∧ Moment q I w H ∧
      Accurate p q H V 1 d w ∧ Accurate p q H V f d w := by
  let a := score d I p q H V f ε
  obtain ⟨hε,hq,h₀,h₁⟩ := score_bounds p q H V f d I he
  have ha : 0 < a := (pow_pos he I).trans_le hε
  let w := a^((I:ℝ)⁻¹)
  have hw : 0 < w := Real.rpow_pos_of_pos ha _
  have hr : w^I = a := Real.rpow_inv_natCast_pow ha.le hI.ne'
  have hu : ε ≤ w := recover_le hw.le hI (hε.trans_eq hr.symm)
  exact ⟨w,hu,hr,⟨hw.le,hq.trans_eq hr.symm⟩,recover hI hd he hu (h₀.trans_eq hr.symm),
    recover hI hd he hu (h₁.trans_eq hr.symm)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite
end

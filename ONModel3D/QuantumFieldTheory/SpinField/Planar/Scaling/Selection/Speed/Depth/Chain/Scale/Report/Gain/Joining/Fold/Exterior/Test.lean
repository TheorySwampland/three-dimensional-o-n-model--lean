module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Linear
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare conditionals for a local test with an independent moment budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior

open Finset MeasureTheory StatisticalMechanics NonGaussian Reference
open Chain.Scale.Report.Gain Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Ladder (Level)
open Real (exp)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {m n N L k : ℕ} {D U : Finset Site}
    {P : Sensor A 0 L} {ν : ProbabilityMeasure Ω}
    {δ ε κ c C M B ρ : ℝ}
open PowerSeries WordJet WordJet.Refine
open Marginal.Correction (stack reciprocal inverse)
variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
variable {r d : ℕ} {f W : Word A n → Direction}

theorem test (hs : Ring ν δ c C) (hC : 0 ≤ C)
    (h : Reported ν q P κ ε) (hε : ε ≤ δ) (hD : D ⊆ box (n/4)) (hn : 32 ≤ n)
    (hU : box n ⊆ U) (hr : 0 < r) (hM : 1 ≤ M) (hB : 0 < B)
    (hf : BoundedJet (table q h.entries_pos (box n)) k (input k r) B f)
    (hw : BoundedJet (table q h.entries_pos (box n)) k (input k r) M W)
    (hu : ∀ x, constantCoeff (W x) = 1) (hF : Local k f) (hW : Local k W) :
    BoundedJet (table q h.entries_pos U) k r (loss k C (2*M)*B*exp (-(rate r c*n)))
      (fun x =>
        conditional (table q h.entries_pos U).mass (read D)
          (W ∘ Meet.Reading.project hU) (f ∘ Meet.Reading.project hU) x -
        conditional (table q h.entries_pos (box n)).mass (read D) W f (Meet.Reading.project hU x)) := by
  have h₁ := (scale hf (inv_pos.mpr hB)).mono (le_trans (inv_mul_cancel₀ hB.ne').le hM)
  have h₂ := change hs hC h hε hD hn hU hr hM h₁ hw hu (hF.times _) hW
  have he := scale h₂ hB
  simp only [Function.comp_def,times,← mul_sub,← mul_assoc,← map_mul,mul_inv_cancel₀ hB.ne',
    map_one,one_mul] at he
  exact he.mono (le_of_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Test
import Mathlib.Tactic.Positivity

/-! Retain the original channel experiment and its projection to the fine input. -/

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

variable {T : Finset Site} {K : Channel d A}

theorem sheet (hs : Ring ν δ c C) (hC : 0 ≤ C)
    (h : Reported ν q P κ ε) (hε : ε ≤ δ) (hD : D ⊆ box (n/4)) (hn : 32 ≤ n)
    (hU : box n ⊆ U) (hr : 0 < r) (hM : 1 ≤ M) (hB : 0 < B)
    (hf : BoundedJet (table q h.entries_pos (box n)) k (input k r) B f)
    (hw : BoundedJet (table q h.entries_pos (box n)) k (input k r) M W)
    (hu : ∀ x, constantCoeff (W x) = 1) (hF : Local k f) (hW : Local k W)
    (hv : K.support T ⊆ U) :
    let p := attach (table q h.entries_pos U) (Meet.Taylor.kernel hv)
    let π := (Meet.Reading.project hU : (↥U → A) → Word A n)
    BoundedJet p k r (loss k C (2*M)*B*exp (-(rate r c*n)))
      (fun x => conditional p.mass (read D ∘ Prod.fst)
          ((W ∘ π) ∘ Prod.fst) ((f ∘ π) ∘ Prod.fst) x -
        conditional (table q h.entries_pos (box n)).mass (read D) W f (π x.1)) := by
  intro p π
  have hi : ∀ g, p.mean (g ∘ Prod.fst) = (table q h.entries_pos U).mean g :=
    input_pull _ _
  rw [conditional_pull hi]
  exact (bounded_pull hi hr k _).mpr (test hs hC h hε hD hn hU hr hM hB hf hw hu hF hW)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior
end

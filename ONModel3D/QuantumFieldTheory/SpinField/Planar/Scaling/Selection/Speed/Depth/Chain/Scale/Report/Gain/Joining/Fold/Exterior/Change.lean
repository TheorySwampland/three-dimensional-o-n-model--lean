module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Fraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Condition the same local weight in a box and in any larger finite window. -/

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

def loss (k : ℕ) (C M : ℝ) :=
  (total k C*(M*M)^2 + total k C*M^2*M)*(M)*(reciprocal k M*reciprocal k M)

def rate (r : ℕ) (c : ℝ) := c/(2*(2*r:ℝ))/2

set_option maxHeartbeats 700000 in
theorem change (hs : Ring ν δ c C) (hC : 0 ≤ C)
    (h : Reported ν q P κ ε) (hε : ε ≤ δ) (hD : D ⊆ box (n/4)) (hn : 32 ≤ n)
    (hU : box n ⊆ U) (hr : 0 < r) (hM : 1 ≤ M)
    (hf : BoundedJet (table q h.entries_pos (box n)) k (input k r) M f)
    (hw : BoundedJet (table q h.entries_pos (box n)) k (input k r) M W)
    (hu : ∀ x, constantCoeff (W x) = 1) (hF : Local k f) (hW : Local k W) :
    BoundedJet (table q h.entries_pos U) k r (loss k C (2*M)*exp (-(rate r c*n)))
      (fun x =>
        conditional (table q h.entries_pos U).mass (read D)
          (W ∘ Meet.Reading.project hU) (f ∘ Meet.Reading.project hU) x -
        conditional (table q h.entries_pos (box n)).mass (read D) W f (Meet.Reading.project hU x)) := by
  let p := table q h.entries_pos U
  let q' := table q h.entries_pos (box n)
  let π := (Meet.Reading.project hU : (↥U → A) → Word A n)
  have hi : ∀ g, p.mean (g ∘ π) = q'.mean g := Word.Survey.push_project q hU
  have hb : 1 ≤ 2*M := by linarith only [hM]
  have ht := fit k r
  have he := project_change (r := 2*(2*r)) hs hC h hε hD hn hU (by omega) hb
    (lower hw hM (by omega) (by omega)) hW
  have hd := project_change (r := 2*(2*r)) hs hC h hε hD hn hU (by omega)
    (one_le_mul_of_one_le_of_one_le hb hb)
    ((lower hw hM (by omega) (by omega)).product (lower hf hM (by omega) (by omega))) (hW.mul hF)
  have hl := lower hw hM (d := (k+1)*(2*(2*r))) (by positivity)
    (Nat.mul_le_mul_left _ (by omega))
  have hl' := (bounded_pull hi (by positivity : 0 < (k+1)*(2*(2*r))) k W).mpr hl
  have hw' := lower hw hM (d := 2*(2*r)) (by omega) (by omega)
  have hv := (lower hw hM (d := 2*(2*(2*r))) (by omega) (by omega)).product
    (lower hf hM (by omega) (by omega))
  have hn' := quotient hr (project_one p.positive (fun x => hu (π x)) (read D))
    (fun x => project_one q'.positive hu (read D) (π x))
    hd he ((bounded_pull hi (by omega : 0 < 2*(2*r)) k _).mpr (hv.project_bound (read D)))
    ((bounded_pull hi (by omega : 0 < 2*(2*r)) k _).mpr (hw'.project_bound (read D)))
    (hl'.project_bound (read D))
    ((bounded_pull hi (by positivity : 0 < (k+1)*(2*(2*r))) k _).mpr (hl.project_bound (read D)))
  refine hn'.mono (le_of_eq ?_)
  unfold rate loss
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior
end

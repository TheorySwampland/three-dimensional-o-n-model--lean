module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Reveals
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Record
import Mathlib.Tactic.Ring

/-! Pass from a common bounding cube to the actual finite region used by the fine input. -/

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

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}

theorem real_change (hs : Ring ν δ c C) (hC : 0 ≤ C)
    (h : Reported ν q P κ ε) (hε : ε ≤ δ) (hD : D ⊆ box (n/4)) (hn : 32 ≤ n)
    (hU : box n ⊆ U) (hk : 0 < k) (hM : 1 ≤ M)
    (F : Word A n → ℝ)
    (hf : Moment (table q h.entries_pos (box n)) (2*k) M F)
    (hF : ReadsOn (fun i : ↥(box n) => i.val ∈ box (n/2)) F) :
    Moment (table q h.entries_pos U) k (4*charge C*M^2*exp (-(c/k/2*n))) (fun x =>
      expect (table q h.entries_pos U) (read D) (F ∘ Meet.Reading.project hU) x -
      expect (table q h.entries_pos (box n)) (read D) F (Meet.Reading.project hU x)) := by
  obtain ⟨N,hN⟩ := (eventually_subset_box U).exists
  have hi : Image (table q h.entries_pos (box N)) (table q h.entries_pos U)
      (Meet.Reading.project hN) := Image.of_mean (Word.Survey.push_project q hN)
  have hj : Image (table q h.entries_pos (box N)) (table q h.entries_pos (box n))
      (Meet.Reading.project (hU.trans hN)) := Image.of_mean (Word.Survey.push_project q _)
  have hr := hs h hε hD hn (hU.trans hN)
  have he : ReadsOn (fun i : ↥(box N) => i.val ∈ box (n/2))
      (F ∘ Meet.Reading.project (hU.trans hN)) :=
    fun x y e => hF _ _ fun i hh => e ⟨i.val,hN (hU i.property)⟩ hh
  have ht := (hj.moment F).mpr hf
  have ha := price hr hk hC hM ht he (view hN hU D).1 (view hN hU D).2
  have hv := view (A := A) (hU.trans hN) (Subset.refl _) D
  have hb := price hr hk hC hM ht he hv.1 hv.2
  rw [← hi.moment]
  refine ((hb.sub ha hk).mono ?_).dom fun x => le_of_eq (congrArg abs ?_)
  · exact le_of_eq (by ring)
  rw [sub_sub_sub_cancel_left]
  exact congrArg₂ (· - ·) (hi.fibre (read D) (F ∘ Meet.Reading.project hU) x).symm
    (hj.fibre (read D) F x).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior
end

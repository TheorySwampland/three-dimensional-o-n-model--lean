module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Overflow.Measure

/-! A true ring score is a conditional expectation on the common private sample. Its tail is dominated by the error from a bounded spin prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Overflow

open Finset Reference MeasureTheory Filter Real
open Meet.Marker (Second)
open Meet.Calibration (normalized)
open Meet.Mixing (mean)
open Survey (Index panel observedAt sites frozen frozen_score)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b : ℕ} {K : Channel b A} {Y : Signal.Mark → ℕ × Finset Site}
    {m : Fin 2 → A → ℝ} {w : List Signal.Mark}
    {p : Letters A} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {o : Ω → Survey.Record Y w A} {u : Index w → ℝ} {f : Index w → Ω → ℝ}
    {O : Index w → MeasurableSpace Ω} {d B E δ : ℝ}

local notation "T" => panel K Y m w
local notation "P" => mean p (sites K Y w)

theorem panel_bound (h : Survey.Fibers K Y m w p μ o f u d) (hu : ∀ i, 0 < u i)
    (i : Index w) (hm : observedAt Y w o i ≤ (inferInstance : MeasurableSpace Ω))
    (hi : Integrable (f i) μ) {Z : Ω → ℝ} (hz : ∀ᵐ x ∂μ, |Z x| ≤ B)
    (he : Second μ (normalized u f i - Z) E) :
    (∑ a ∈ (T).atoms, P ((T).joint a) *
      (if B + 1 < |(T).score P a i| then 1 else 0)) ≤ E^2 := by
  have hp := h.positive hu
  obtain ⟨I,hI,key,v,hY,hv,heq⟩ := h.observation hp hu i (Survey.complete K Y m w i)
  have hd := hv.trans (Meet.Calibration.conditional hm hY (sqrt_pos.mpr (hu i)) hi heq)
  have hh : Integrable (normalized u f i) μ := hi.smul (√(u i))⁻¹
  have ht : (fun x => (T).score P (o x) i) =ᵐ[μ]
      μ[normalized u f i | observedAt Y w o i] := by
    filter_upwards [hd] with x hx
    exact (frozen_score T P hp _ _).symm.trans hx
  refine Eq.trans_le ((h.record hp).integral
    (fun a => if B + 1 < |(T).score P a i| then 1 else 0)).symm ?_
  exact measured hm hh ht hz he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Overflow
end

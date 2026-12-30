module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Compact
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Choice
import Mathlib.Data.Finsupp.Encodable

/-! A compact coefficient box permits Borel choice directly from the
measured words. No measurable choice of the initial formal representatives
is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic

open Terminal Selection.Projection Extension
open Equator.Loop.Time.Lower.Frame (compact_choice)

variable {ι α Ω : Type} [Fintype ι] [MeasurableSpace Ω] {F : ι → Formal ι}
    {T : Observation ι α} {z : Ω → α} {P : Ω → Formal ι} {B : (ι →₀ ℕ) → ℝ}

set_option synthInstance.maxSize 1024 in
theorem choose_box (hm : ∀ w : List ι, Measurable fun t => T.seed (w.foldl T.shift (z t)))
    (hp : ∀ t, Agrees F T (z t) (P t)) (hb : ∀ d, 0 ≤ B d)
    (h : ∀ t, Admits F B (P t)) :
    ∃ q : Ω → Formal ι, (∀ d, Measurable fun t => MvPowerSeries.coeff d (q t)) ∧
      (∀ t, P t - q t ∈ forceIdeal F) ∧ ∀ t d, ‖MvPowerSeries.coeff d (q t)‖ ≤ B d := by
  let S := {x : (ι →₀ ℕ) → ℂ | ∀ d, x d ∈ Metric.closedBall 0 (B d)}
  have hS : IsCompact S := isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : Nonempty S := ⟨⟨fun _ => 0,fun d => Metric.mem_closedBall_self (hb d)⟩⟩
  let f : S → Formal ι := fun x => x.val
  have hf (d) : Continuous fun x => MvPowerSeries.coeff d (f x) :=
    (continuous_apply d).comp continuous_subtypeVal
  let V := {x : (List ι → ℂ) × S | Agrees F (words x.1) [] (f x.2)}
  obtain ⟨g,hg,hg'⟩ := compact_choice V (closed_agrees F f hf)
  let y := fun t w => T.seed (List.foldl T.shift (z t) w)
  have hy : Measurable y := measurable_pi_iff.mpr hm
  have hw (t) : Agrees F (words (y t)) [] (P t) := by
    intro a ha n hF
    rw [show (words (y t)).lift a [] = T.lift a (z t) from lift_words T (z t) a]
    exact hp t a ha n hF
  have he (t) : ∃ x, (y t,x) ∈ V := by
    obtain ⟨q,hq,hb'⟩ := h t
    have hx : (fun d => MvPowerSeries.coeff d q) ∈ S := by
      intro d
      rw [Metric.mem_closedBall,dist_zero_right]
      exact hb' d
    exact ⟨⟨_,hx⟩,(hw t).congr hq⟩
  refine ⟨fun t => f (g (y t)),fun d => (hf d).measurable.comp (hg.comp hy),
    fun t => (hw t).sub (hg' (y t) (he t)),fun t d => ?_⟩
  have hq := (g (y t)).property d
  rwa [Metric.mem_closedBall,dist_zero_right] at hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic
end

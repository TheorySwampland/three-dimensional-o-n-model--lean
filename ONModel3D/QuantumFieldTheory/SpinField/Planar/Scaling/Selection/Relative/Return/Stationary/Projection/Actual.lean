module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Tangent

/-! The actual center graph satisfies the unnormalized one-letter
Bayes numerator identity with the genuine omitted posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Insertion
open Module MvPowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {A ι : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A}
    {hk : K.push q = q} {e : Estimates hk} [Fintype ι] [DecidableEq ι]
    {i : Site}

theorem numerator_of_read (w : Density ι e)
    (x : ↥({i} : Finset Site) → A) (p : Row ι hk)
    (hp : ∀ d, eliminate e i (p d) = p d)
    (he : lift (w.gamma i) (linear (flag {i} x) (Series.embed ⟨_,regular_one e⟩)) = Series.ofFn p) :
    (fun d => numeratorLetter e i x (w.entry d)) =
      convolve p (fun d => eliminate e i (w.entry d)) := by
  have hs : linear (eliminate e i) (Series.ofFn p) = Series.ofFn p :=
    Series.ext fun d => (term_linear _ _ d).trans (hp d)
  change operate (normalized (eliminate e i) w.operator) _ = _ at he
  rw [← normalized_fixed w.operator_zero (eliminate_square e i) _ hs,
    normalized_same w.operator_zero,show operate w.operator (Series.ofFn p) = w.reading _ from rfl,
    eliminate_blend w i _ hs] at he
  funext d
  have hz := congrArg (term d) he
  rw [term_linear,operate,linear_embed,lift_embed,blend_term] at hz
  simp only [term_linear,Density.reading,operate,lift_embed,term_ofFn] at hz
  change eliminate e i (times (w.entry d) (flag {i} x ⟨_,regular_one e⟩)) = _ at hz
  rw [multiply_cut,times_unit e] at hz
  refine hz.trans (Finset.sum_congr rfl fun a _ => ?_)
  change times (p a.1) (eliminate e i (times (w.entry a.2) ⟨_,regular_one e⟩)) = _
  rw [times_unit e]

open Packet.Field

variable {Q : FieldLaw 2} {Δ : ℝ} {r : ℕ} {v : Model Q Δ m A} (s : Low.Setup v r)

abbrev outputPotential : Series (Fin r) (regular v.fixed) :=
  change (step s.dynamics.F) s.dynamics.potential

theorem output_origin : term 0 (outputPotential s) = 0 :=
  (change_initial (step_zero s.dynamics.graph.zero) _).trans s.dynamics.initial

theorem packet_missing_root (i : Site) :
    ∃ V, Predicts (weight_box v.estimates s.dynamics.potential s.dynamics.initial) (puncture i) V ∧
      RootEquation (weight_root v.estimates (outputPotential s) (output_origin s) v.homogeneous i) i V := by
  obtain ⟨V,hV,hR⟩ := root_equation v.screen v.homogeneous s.dynamics.posterior
    s.dynamics.potential s.dynamics.initial i
  refine ⟨V,hV,fun x => ?_⟩
  rw [same_gradient v.estimates v.homogeneous (output_origin s)
    (rootCoordinate_origin v.homogeneous s.dynamics.T s.dynamics.initial) i
    (s.dynamics.root_gradient i)]
  exact hR x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end

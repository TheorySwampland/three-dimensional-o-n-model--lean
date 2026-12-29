module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control.Higher
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Setup

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Local.Control

open Reference Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Moment
open MeasureTheory Filter Finset
open LocalTest (regular regular_moment)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}

open Reference.Action Reference.Action.Series
open Meet.Restart.Layer (average unitTest)
open MvPowerSeries

variable {ι : Type} [Fintype ι] [DecidableEq ι] {e : Estimates hk}
    {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)} {w : ℕ → LocalTest.Density ι e}
    {F : ι → MvPowerSeries ι ℝ} {R : Series ι (Module.Dual ℝ (regular hk))}

/-- A single spatial weight and a single finite moment control each
coefficient of the invariant law. They may depend on the degree. -/
theorem law (ht : LocalTest.Approaches w cubes.box T)
    (hz : ∀ i, constantCoeff (F i) = 0) (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (h : Center.Law F T (average hk) (unitTest e) R) (d : ι →₀ ℕ) :
    Packet.Controlled (term d R) := by
  change Bound (fun x => ‖term d R x‖)
  have hw : WellFounded (fun a b : ι →₀ ℕ => a.degree < b.degree) :=
    (measure fun a : ι →₀ ℕ => a.degree).wf
  refine hw.induction (C := fun j => Bound (fun x => ‖term j R x‖)) d ?_
  intro j ih
  have hh := higher_bound (Q := R) hz hd (posterior ht) j ih
  have hm := (mean hk).smul (norm_nonneg (term j R (unitTest e)))
  refine (hm.add (green e hh)).mono fun x => ?_
  rw [poisson h ht.start j x,← norm_mul]
  exact norm_add_le _ _

open Critical Packet.Field

variable {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A} {r : ℕ}

/-- Apply the bound to the same low-energy dynamics used for the
period experiment and all of its word observations. -/
theorem coefficient (s : Low.Setup v r) (d : Fin r →₀ ℕ) :
    Packet.Controlled (term d s.dynamics.Q) :=
  law (s.dynamics.posterior _ s.dynamics.initial).approaches
    s.dynamics.graph.zero s.dynamics.graph.flat s.dynamics.law d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Local.Control
end

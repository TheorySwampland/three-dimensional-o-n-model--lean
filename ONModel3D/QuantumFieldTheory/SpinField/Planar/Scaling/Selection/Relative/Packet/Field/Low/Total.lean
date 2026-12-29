module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Linear

/-! Apply the first variation to the very same posterior that
defines the signed center law. Vanishing of all word coefficients
forces zero total self-covariance of this actual potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Setup

open Critical Reference Meet.Reading Filter
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recovery.Letter.Restart.Symmetry (Group3)
open Annulus.Symmetry (fixed action)
open LocalTest (regular)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {w : space Q Δ}
variable {r : ℕ} (s : Setup v r) (u : Fin r → ℝ)

open Meet.Restart.Layer (average advance shiftMap)
open Annulus.Symmetry (fixedEigen)
open Stress.Insertion.Radial (Lowest)
open Reference.Action.Series (term)
open NonGaussian (betaChi)
open Module

open Meet.Reading.Orbit.Insertion (finiteWeights)
open MvPowerSeries

theorem differential {D : Dual ℝ (regular v.fixed)}
    (hD : Susceptibility.Reads v.homogeneous (s.potential u) D) :
    Center.differential s.dynamics.Q u = D := by
  let h := fun d => term d s.dynamics.potential
  have ht : LocalTest.Approaches (finiteWeights v.estimates h s.dynamics.initial)
      cubes.box (s.dynamics.T s.dynamics.potential) :=
    (s.dynamics.posterior _ s.dynamics.initial).approaches
  exact Susceptibility.Reads.identify v.screen v.homogeneous ht s.dynamics.law
    s.dynamics.graph.zero s.dynamics.graph.flat (u := u) (s.fixed u) (s.mean u) hD

def Silent : Prop :=
  ∀ z, ∑ j, u j * coeff (Finsupp.single j 1)
    (Center.Test.words v.estimates s.dynamics.Q z) = 0

def Vanishes : Prop :=
  HasSum (fun i =>
    ⟪(s.potential u).val,(shiftMap v.fixed v.homogeneous i (s.potential u)).val⟫) 0

theorem total {D : Dual ℝ (regular v.fixed)}
    (hD : Susceptibility.Reads v.homogeneous (s.potential u) D) (hc : Controlled D)
    (hz : s.Silent u) : s.Vanishes u :=
  hD.zero v.homogeneous hc (s.differential u hD) v.estimates hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Setup
end

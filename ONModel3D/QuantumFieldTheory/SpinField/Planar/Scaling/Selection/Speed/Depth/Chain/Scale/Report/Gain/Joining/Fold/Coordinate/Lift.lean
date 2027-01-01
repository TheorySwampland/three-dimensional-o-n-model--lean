module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Reading
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lift any real local test to the same finite prediction panel.
Its constant term comes from the true average and the higher terms
come from the homogeneous rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate

open Filter Finset Reference Meet Meet.Reading Meet.Trajectory
open Meet.Posterior (Base)
open Meet.Resolvent (Sequence)
open Meet.Detection (signal)
open PowerSeries WordJet
open Marginal
open scoped Topology Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k m N s : ℕ} {D : Detector A X} {i : ℤ}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {T : Base ℕ X (Test.Dual A)}

variable [FiniteDimensional ℝ X] {q : Letters A}
    {G : ℕ → X → Reverse.Row A m}

def panel (hq : ∀ S x, 0 < entries q S x) (G : ℕ → X → Reverse.Row A m)
    (hn : N ≤ m) (f : Reverse.Test A N) (x : X) :=
  Advance.weighted (Update.average hq m) (fun d => G d x)
    (fun y => PowerSeries.C (Reverse.lift hn f y))

omit [FiniteDimensional ℝ X] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem panel_zero (hq : ∀ S x, 0 < entries q S x) (hn : N ≤ m)
    (f : Reverse.Test A N) (x : X) :
    coeff 0 (panel hq G hn f x) = (Test.sample q hq).law ((Test.tests A).expand (box N) f) := by
  rw [panel,Advance.weighted_zero]
  simp only [coeff_zero_eq_constantCoeff_apply,constantCoeff_C]
  exact (Update.Clip.average_lift hq hn f).trans (Update.Clip.average_sample hq N f)

omit [MeasurableSpace A] [BorelSpace A] in
theorem restored (hn : N ≤ m) (f : Reverse.Test A N) (x : X) (d : ℕ)
    (hu : Ray.unit (G d)) (hg : Ray.graded (d+1) (G d)) :
    Window.evaluate N f ((Ray.row (directions X) G).terms (d+1) (fun _ => x)) =
      G d x (Reverse.lift hn f) := by
  rw [Ray.diagonal _ _ hu hg]
  change Reverse.extend _ ((Test.tests A).expand (box N) f) = _
  rw [Reverse.extend_apply,Reverse.crop_local hn]

theorem lift (hq : ∀ S x, 0 < entries q S x)
    (ht : T.law s i = (Test.sample q hq).law)
    (hR : R s 0 = 0)
    {P : FormalMultilinearSeries ℝ X X}
    (hc : Kernel.functional (layer (R s)) i = (Ray.row (directions X) G).terms.comp P)
    (hg : ∀ d < k, Ray.unit (G d) ∧ Ray.graded (d+1) (G d))
    (hn : N ≤ m) (f : Reverse.Test A N) (x : X) :
    Grade.linked k (reading ((Test.tests A).cylinders.words T R i) s x f,
      fun t => panel hq G hn f (curve k P x t)) := by
  refine (Coordinate.comp (Ray.row (directions X) G).terms P (Window.evaluate N f)
    ((Test.sample q hq).law ((Test.tests A).expand (box N) f)) x k).congr ?_
  intro j hj
  cases j with
  | zero =>
    constructor
    · exact (read_zero ..).trans ((reading_zero (T := T) (R := R) x f hR).trans (by rw [ht])).symm
    intro t
    exact (read_zero ..).trans (panel_zero ..).symm
  | succ j =>
    constructor
    · rw [read_succ,reading_succ,hc]
    intro t
    obtain ⟨h₁,h₂⟩ := hg j hj
    dsimp only [panel]
    rw [read_succ,Advance.weighted_real]
    exact restored hn f _ j h₁ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate
end

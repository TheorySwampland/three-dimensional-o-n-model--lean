module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Forward.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Horizon.Neighbor

/-! Uniform forward prediction on the same actual rows as the ancestor comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Forward

open Filter Finset Reference Meet Meet.Reading Meet.Trajectory
open Meet.Posterior (Base)
open Meet.Resolvent (Sequence)
open Meet.Detection (signal)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine)
open Overlap (pushTest)
open scoped Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N k s : ℕ} {K : Channel (width m) A} {i : ℤ}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {T : Base ℕ X (Test.Dual A)}

open Meet.Weight (actual)
open Shift.Scale (radius)
open Center (contraction)
variable [FiniteDimensional ℝ X]
    {a w J : ℕ → ℝ} {l : Filter ℕ} {j S R₀ : ℕ → ℕ}
    {F : Jet.Laws A X S} {D : Detector A X} {hc : Mixing.Interior K}

open Chain.Scale.Report (layers)
variable [MeasurableSpace A] [BorelSpace A]
    {ι : Type} [Fintype ι] {g : Filter ℕ} {Z : ℕ → Letters A}
    {q : ℕ} {κ : ℝ} {p : ℕ → ℤ → Letters A} {u : Letters A}
    {b : Module.Basis ι ℝ X} {e : Letter.Pattern A → MvPowerSeries ι ℝ}
    (h : Linked l w q K u κ D p (layers Z))

local notation "Q" => Test.samples h.lower h.source.floor
local notation "t₀" => Row.base Q (Row.rows w J (measured_rows (Jet.row R₀ F))) (D.pull K)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem result (ha : Ray.Aligned g (layers Z) b D e (Jet.row R₀ F))
    (hw : Horizon.Wide g l w J a R₀ S)
    (hr : Compare.Response l (actual w J) t₀ (Test.tests A).mass
      ((Test.tests A).cylinders.operator D) R)
    (hx : Label.Exact l (actual w J) t₀ R) (hc : Mixing.Interior K) (hN : D.sites ⊆ box N)
    (hstep : ∀ᶠ s in g, K.push (Z s) = Z (s+1))
    (haxis : ∀ d, ∃ C : ℝ, ∀ᶠ s in g, ∀ x : X, ‖x‖ ≤ 1 →
      ‖Overlap.axis D R₀ F s d (fun _ => x)‖ ≤ C)
    (hpushed : ∀ i : Position l a,
      Overlap.Pushed l a (fun s => move (i.val s) s) hc R₀ F)
    (hagrees : ∀ i : Position l a,
      Overlap.Agrees l a (fun s => move (i.val s) s) D R₀ F) :
    Word.Survey.Forward l a (actual w J) K ((Test.tests A).cylinders.words t₀ R) := by
  intro k B _ M
  apply Field.select hw.active B
  intro i
  have hn : ∀ᶠ s in l, move (i.val s+1) s = move (i.val s) s+1 := hw.moving_next i
  have hz : ∀ᶠ s in l, K.push (layers Z s (i.val s)) = layers Z s (i.val s+1) := by
    filter_upwards [(hw.position i).eventually hstep,hn] with s hs he
    rw [layers,layers,he]
    exact hs
  have hp := pair hw.active (hw.position i) (hw.next_position i) hN
    (Window.prices (directions X) ha.priced) haxis (hpushed i) (hagrees i)
  exact position hw.active hr hx i hn hz hp k B M

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Forward
end

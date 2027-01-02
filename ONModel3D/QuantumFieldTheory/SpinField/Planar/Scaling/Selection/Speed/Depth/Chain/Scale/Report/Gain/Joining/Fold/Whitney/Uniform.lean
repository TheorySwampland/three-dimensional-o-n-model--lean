module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Select
import Mathlib.Tactic.Positivity

/-! Selecting a failing test inside the prescribed window retains its fixed width multiplier, rather than an estimate for a larger window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Filter Finset Asymptotics Reference
open Meet (PositiveScale window depth)
open Meet.Reading (positive)
open Actual.Reverse (lift)
open Actual.Window (evaluate)
open Actual.Overlap (readout)
open Actual.Update (average)
open Actual.Residual (unitScale)
open Chain.Scale.Report (layers)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l g : Filter ℕ} {w : ℕ → ℝ} {κ : ℝ} {D : Detector A X}
    {Z : ℕ → Letters A} {hκ : 0 < κ} {hz : ∀ s, Lower (Z s) κ}
    {G : ℕ → Actual.Row (Actual.Test.tests A) X}
    {s t k n N r B : ℕ} {x : X}

open Meet.Trajectory (Position)

theorem select_layer (hw : PositiveScale l w) (B : ℕ) {P : ℕ → ℤ → Prop}
    (h : ∀ i : Position l w, (∀ᶠ s in l, ((i.val s).natAbs:ℝ) ≤ B*window w s) →
      ∀ᶠ s in l, P s (i.val s)) :
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window w s → P s i := by
  let crop (i : ℕ → ℤ) (s : ℕ) :=
    if ((i s).natAbs:ℝ) ≤ B*window w s then i s else 0
  have hu (i : ℕ → ℤ) : ∀ᶠ s in l, ((crop i s).natAbs:ℝ) ≤ B*window w s := by
    filter_upwards [hw.large] with s hs
    unfold crop
    split
    · exact ‹_›
    simp only [Int.natAbs_zero,Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hs)
  have hv := Actual.Ancestor.Coordinate.Field.select hw B
    (P := fun s i => (i.natAbs:ℝ) ≤ B*window w s → P s i) (fun i => by
      filter_upwards [h ⟨crop i.val,B,Nat.cast_nonneg _,hu _⟩ (hu _)] with s hs hi
      change P s (crop i.val s) at hs
      unfold crop at hs
      rwa [ite_eq_left hi] at hs)
  exact hv.mono fun _ hs i hi => hs i hi hi

theorem select_test {A : Type} {r : ℕ → ℕ}
    {P : ∀ s, Actual.Reverse.Test A (r s) → Prop}
    (h : ∀ f : ∀ s, Actual.Reverse.Test A (r s), (∀ᶠ s in l, ∀ z, |f s z| ≤ 1) →
      ∀ᶠ s in l, P s (f s)) :
    ∀ᶠ s in l, ∀ f : Actual.Reverse.Test A (r s), (∀ z, |f z| ≤ 1) → P s f := by
  have sel (s : ℕ) : ∃ f : Actual.Reverse.Test A (r s), (∀ z, |f z| ≤ 1) ∧
      (P s f → ∀ g, (∀ z, |g z| ≤ 1) → P s g) := by
    by_cases he : ∃ g, (∀ z, |g z| ≤ 1) ∧ ¬ P s g
    · obtain ⟨g,hg,ht⟩ := he
      exact ⟨g,hg,fun h => (ht h).elim⟩
    exact ⟨0,fun _ => by simp,fun _ g hg => Classical.byContradiction fun hn => he ⟨g,hg,hn⟩⟩
  choose f hf using sel
  exact (h f (.of_forall fun s => (hf s).1)).mono fun s hs => (hf s).2 hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Common.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Table
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Consistency identifies local forecasts and their laws on every larger reading cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k j d : ℕ} {r C₀ δ y H : ℝ} {v : Direction}

open Critical Reference
open Survey (Index sites included Record Output singleDraw)
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Profile (Panel base unitSeries)

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : ℕ} (K : Channel (width b) A) (Y : Signal.Mark → ℕ × Finset Site)
    (m : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X) (s : ℕ) (n : ℤ) (x : X)
    (a : Signal.Mark) (w : List Signal.Mark) {S : Finset Site}
local notation "V" => Survey.support K Y a
local notation "G" => Profile.test U s n
local notation "P" => Survey.panel K Y m w
local notation "R" => fun i : Index w => Y (w.get i)

variable {U s n} (hc : Consistent U s n)

include hc in
theorem raw_leg (o : Record Y w A) (i : Index w) :
    raw K Y m U s n x (w.get i) (o i) = (P).leg G o i x := by
  rw [raw,hc (included K Y w i) (marginal K Y (w.get i) (o i)),
    hc (included K Y w i) (pair K Y m (w.get i)),
    hc (included K Y w i) (marked K Y m (w.get i) (o i))]
  rfl

include hc in
theorem same_test {T : Finset Site} (f : (↥S → A) → ℝ) (g : (↥T → A) → ℝ)
    (h : ∀ y : ↥(S ∪ T) → A, f (project subset_union_left y) = g (project subset_union_right y)) :
    Profile.test U s n f = Profile.test U s n g := by
  rw [hc (show S ⊆ S ∪ T from subset_union_left) f,
    hc (show T ⊆ S ∪ T from subset_union_right) g]
  exact congrArg (Profile.test U s n) (funext h)

include hc in
theorem draw_test (i : Index w) (hi : Entry.support K (R i) ⊆ S)
    (u : Output Y w A i) :
    G (singleDraw K Y w i u) =
      G (fun y => (Entry.sample K (R i) hi).prob y u) :=
  same_test hc _ _ (fun _ => rfl)

include hc in
theorem joint_test (hi : ∀ i : Index w, Entry.support K (R i) ⊆ S) (o : Record Y w A) :
    G (Survey.joint K Y w o) =
      G (fun y => ∏ i, (Entry.sample K (R i) (hi i)).prob y (o i)) :=
  same_test hc _ _ (fun _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each common-cylinder reading has both its joint series bound and its individual absolute error bound. -/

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
open Meet.Mixing (mean)

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : ℕ} (K : Channel (width b) A) (Y : Signal.Mark → ℕ × Finset Site)
    (m : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X) (s : ℕ) (n : ℤ) (x : X)
    (a : Signal.Mark) (w : List Signal.Mark) {S : Finset Site}
local notation "V" => Survey.support K Y a
local notation "G" => Profile.test U s n
local notation "P" => Survey.panel K Y m w
local notation "R" => fun i : Index w => Y (w.get i)

variable {U s n} (hb : Baseline U s n)
    (hi : ∀ i : Index w, Entry.support K (Y (w.get i)) ⊆ S)
local notation "Q" => table hb S x
local notation "T₁" => fun i : Index w => Entry.sample K (Y (w.get i)) (hi i)
local notation "f₁" => fun i : Index w => forecast K Y m U s n x (w.get i) k r C₀ δ

def Observed (k : ℕ) (r C₀ δ c B : ℝ) (j : ℕ) : Prop :=
  testNorm k r ((Q).law (∏ i, report (T₁ i)
    (forecast K Y m U s n x (w.get i) k r C₀ δ)) - (P).series G x) ≤
      exp (-c*j) * ((k+1:ℝ)*(2*B))^(w.length+1) ∧
  ∀ i : Index w, ∑ o, (Q).charge (T₁ i) o *
    |coeff 0 (forecast K Y m U s n x (w.get i) k r C₀ δ o) -
      coeff 0 (raw K Y m U s n x (w.get i) o)| ≤ exp (-c*j) * B

theorem observe [MeasurableSpace A] (hc : Consistent U s n) {q : Letters A}
    (he : base ∘ Profile.test U s n (S := sites K Y w) = mean q (sites K Y w))
    {c B : ℝ} (h : Close P G x (mean q (sites K Y w)) k r C₀ δ c B j) :
    Observed K Y m x w hb hi k r C₀ δ c B j := by
  refine ⟨?_,thin_cost K Y m x w hc hb q he hi h⟩
  rw [law_forecast K Y m x w hc hb hi,← Survey.panel_card K Y m w]
  exact h.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf
end

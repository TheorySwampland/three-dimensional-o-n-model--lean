module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Read
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Take the one-leg marginal of a joint panel before measuring its absolute cutoff error. -/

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

open Meet.Mixing (mean)
variable {U s n} (hc : Consistent U s n) (hb : Baseline U s n)
    [MeasurableSpace A] (q : Letters A)
    (he : base ∘ Profile.test U s n (S := sites K Y w) = mean q (sites K Y w))
    (hi : ∀ i : Index w, Entry.support K (Y (w.get i)) ⊆ S)
local notation "Q" => table hb S x
local notation "T₁" => fun i : Index w => Entry.sample K (Y (w.get i)) (hi i)

include hc he in
theorem single_charge (i : Index w) (f : Output Y w A i → ℝ) :
    ∑ o, (Q).charge (T₁ i) o * f o =
      ∑ z : Record Y w A, mean q (sites K Y w) (Survey.joint K Y w z) * f (z i) := by
  refine Eq.trans ?_ (Survey.single_mass K Y w q i f).symm
  refine sum_congr rfl fun o _ => congrArg (· * f o) ?_
  rw [Model.charge,table_mass,← draw_test K Y w hc i (hi i) o]
  exact congrFun he _

include hc he in
theorem thin_cost {c B : ℝ}
    (h : Close P G x (mean q (sites K Y w)) k r C₀ δ c B j) (i : Index w) :
    ∑ o, (Q).charge (T₁ i) o *
      |coeff 0 (forecast K Y m U s n x (w.get i) k r C₀ δ o) -
        coeff 0 (raw K Y m U s n x (w.get i) o)| ≤ exp (-c*j)*B := by
  rw [single_charge K Y x w hc hb q he hi i]
  refine le_trans (le_of_eq (sum_congr rfl fun o _ => ?_)) (h.2 i (mem_univ i))
  rw [forecast,raw_leg K Y m x w hc o i]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf
end

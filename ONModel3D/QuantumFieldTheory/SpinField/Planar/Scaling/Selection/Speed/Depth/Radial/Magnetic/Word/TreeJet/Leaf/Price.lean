module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Divisor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Load
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Independent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The pair depends only on the mark. Sum out the actual one-ring marginal in the paid reading to price the normalized reference in every finite test norm. -/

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


open MeasureTheory

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {U s n} {q : Letters A}

theorem pair_cost {M : ℝ} (hc : Consistent U s n)
    (h : Survey.Paid K Y m w U s n q x (k+1) d M) (hd : d ≠ 0)
    (i : Index w) :
    testNorm k 1 (unitSeries (G (pair K Y m (w.get i))) x) ≤ M := by
  have he : G (pair K Y m (w.get i)) = G (Survey.reference K Y m w i) :=
    hc (included K Y w i) _
  rw [he]
  let μ := Density.mass (singleDraw K Y w i) q
  have hp (z : Output Y w A i) : 0 ≤ μ z :=
    sum_nonneg fun _ _ => mul_nonneg measureReal_nonneg ((Survey.single_channel K Y w i).nonneg _ _)
  let f := Survey.legCost K Y m w U s n x (k+1) i
  let v := unitSeries (G (Survey.reference K Y m w i)) x
  have hf (z) : 1 + testNorm (k+1) 1 v ≤ f z := by
    unfold f Survey.legCost v
    dsimp only
    exact (add_le_add (le_add_of_nonneg_right (apply_nonneg ..)) le_rfl).trans
      (le_add_of_nonneg_right (apply_nonneg ..))
  have hm : ∑ z, μ z = 1 := (Survey.single_channel K Y w i).total_mass q
  calc
    _ = ∑ z, μ z * testNorm k 1 v := by rw [← sum_mul,hm,one_mul]
    _ ≤ _ := le_trans (sum_le_sum fun z _ => ?_) (h.2 i)
  have hz : 1 ≤ f z := (le_add_of_nonneg_right (apply_nonneg ..)).trans (hf z)
  exact mul_le_mul_of_nonneg_left ((Wedge.mono (Nat.le_succ k) _ _).trans
    ((le_add_of_nonneg_left zero_le_one).trans ((hf z).trans (le_self_pow₀ hz hd)))) (hp z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf
end

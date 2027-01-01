module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Restrict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Panel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The product of private reports integrates to the clipped panel series on a single common cylinder. -/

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

theorem law_prod {Ω I : Type} [Fintype Ω] [Fintype I] [DecidableEq I] {J : I → Type}
    [∀ i, Fintype (J i)] (Q : Model Ω) (T : ∀ i, Kernel Ω (J i)) (f : ∀ i, J i → Direction) :
    Q.law (∏ i, report (T i) (f i)) =
      ∑ o : ∀ i, J i, Q.raw (fun x => ∏ i, (T i).prob x (o i)) * ∏ i, f i (o i) := by
  simp only [Model.raw,Model.law,Finset.prod_apply,report,Fintype.prod_sum,prod_mul_distrib,
    map_prod,mul_sum,sum_mul,mul_assoc]
  exact sum_comm

variable {U s n} (hc : Consistent U s n) (hb : Baseline U s n)
    (hi : ∀ i : Index w, Entry.support K (Y (w.get i)) ⊆ S)
local notation "Q" => table hb S x
local notation "T₁" => fun i : Index w => Entry.sample K (Y (w.get i)) (hi i)
local notation "f₁" => fun i : Index w => forecast K Y m U s n x (w.get i) k r C₀ δ

include hc in
theorem law_forecast :
    (Q).law (∏ i, report (T₁ i) (f₁ i)) = reduced P G x k r C₀ δ := by
  rw [law_prod (Q) T₁ f₁]
  refine sum_congr rfl fun o _ => congrArg₂ (· * ·) ?_ ?_
  · exact (table_raw hb _).trans (congrFun (joint_test K Y w hc hi o).symm x)
  refine prod_congr rfl fun i _ => ?_
  exact congrArg (clip k r C₀ δ) (raw_leg K Y m x w hc o i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf
end

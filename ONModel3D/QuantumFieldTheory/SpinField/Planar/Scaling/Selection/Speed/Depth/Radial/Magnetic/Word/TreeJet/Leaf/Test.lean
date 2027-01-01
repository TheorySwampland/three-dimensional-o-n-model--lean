module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Word
import Mathlib.Tactic.Positivity

/-! A bounded test on one thin record reads its full signed clipping discrepancy. The proof sums out every unused record before taking the norm. -/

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


theorem selected {Ω ι : Type} [Fintype ι] [DecidableEq ι] {I : ι → Type}
    [∀ i, Fintype (I i)] (F : ∀ i, Kernel Ω (I i)) (i : ι) (f : I i → Direction) :
    report (Kernel.independent F) (fun z => f (z i)) = report (F i) f := by
  funext a
  ext n
  simp only [report,map_sum,coeff_C_mul]
  exact TreeJet.marginal F i a (fun z => coeff n (f z))

theorem single_row (hc : Consistent U s n) (i : Index w)
    (f : Survey.Output Y w A i → Direction) :
    (Q).law (report (T₁ i) f) =
      ∑ o : Record Y w A, G (Survey.joint K Y w o) x * f (o i) := by
  rw [← selected T₁ i f]
  let Z := Kernel.independent T₁
  have hh : (Q).law (report Z (fun o => f (o i))) =
      ∑ o, (Q).raw (fun y => Z.prob y o) * f (o i) := by
    simp only [Model.law,Model.raw,report,mul_sum,sum_mul,mul_assoc]
    exact sum_comm
  refine hh.trans (sum_congr rfl fun o _ => congrArg (· * f (o i)) ?_)
  exact (table_raw hb _).trans (congrFun (joint_test K Y w hc hi o).symm x)

theorem test (hc : Consistent U s n) {c B : ℝ}
    (h : Directional P G x k r C₀ δ c B j) (i : Index w)
    (f : Survey.Output Y w A i → Direction) (hf : ∀ o, testNorm k r (f o) ≤ 1) :
    testNorm k r ((Q).law (report (T₁ i)
      ((raw K Y m U s n x (w.get i) - f₁ i)*f))) ≤ exp (-c*j)*defect k B := by
  rw [single_row K Y x w hb hi hc i]
  refine (map_sum_le_sum ..).trans (le_trans ?_ (h i (mem_univ i)))
  refine sum_le_sum fun o _ => ?_
  simp only [Pi.mul_apply,Pi.sub_apply,forecast,raw_leg K Y m x w hc]
  rw [← mul_assoc]
  exact (map_mul_le_mul ..).trans (mul_le_of_le_one_right (apply_nonneg ..) (hf _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf
end

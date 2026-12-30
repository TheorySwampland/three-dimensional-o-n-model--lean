module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Near.Reduce
import Mathlib.Tactic.Ring

/-! The exact chain rule in both variables. Each summand has only
an extra subset of the two covers in the conditioning set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Shell

open Filter MeasureTheory Finset StatisticalMechanics
open UniqueCFT.Entropy (cmi cmi_symm cmi_chain Submodular)
open Stress.Fixed.Construction.Displacement.Report

variable {R r n t k l : ℕ} {o c d : Site} {A B J P T U V : Finset Site}

variable {F : Finset Site → ℝ} {C : ℝ} {I D : Finset Site} {K L : Site → Finset Site}

private theorem one_side (h : ∀ i ∈ I, ∀ E ⊆ I.biUnion K, cmi F P (J ∪ E) (K i) ≤ C) :
    cmi F P J (I.biUnion K) ≤ I.card * C := by
  induction I using Finset.induction_on with
  | empty => simp [cmi]
  | @insert i I hi ih =>
    rw [biUnion_insert,union_comm (K i),cmi_chain,card_insert_of_notMem hi,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul]
    have he : I.biUnion K ⊆ (insert i I).biUnion K := by rw [biUnion_insert]; exact subset_union_right
    exact add_le_add (ih (fun j hj E hE => h j (mem_insert_of_mem hj) E (hE.trans he)))
      (h i (mem_insert_self ..) _ he)

theorem chain (ha : A = I.biUnion K) (hb : B = D.biUnion L)
    (h : ∀ i ∈ I, ∀ j ∈ D, ∀ E ⊆ A, ∀ G ⊆ B, cmi F (K i) (J ∪ E ∪ G) (L j) ≤ C) :
    cmi F A J B ≤ (I.card:ℝ) * (D.card * C) := by
  rw [cmi_symm,ha]
  refine one_side (K := K) fun i hi E hE => ?_
  rw [cmi_symm,hb]
  exact one_side (K := L) (fun j hj G hG => h i hi j hj E (ha.symm ▸ hE) G (hb.symm ▸ hG))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Shell
end

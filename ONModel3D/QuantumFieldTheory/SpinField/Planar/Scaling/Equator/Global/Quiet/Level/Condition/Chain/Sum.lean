module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Chain.Pack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Definition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Chain the classical information over the two sets of blocks.
Each partial reading is a subset of the original records and the
two wings, so no additional sheets are needed in the estimate. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Chain

open Finset MeasureTheory StatisticalMechanics
open Equator.Prior.Sheet (Thin)
open UniqueCFT.Entropy (cmi cmi_chain cmi_symm)

variable {P S Q : Finset Site} {a b : Site} {N R : ℕ} {B e : ℝ}

private theorem sum_right (H : Finset Site → ℝ) (I : Finset Site)
    (h : ∀ i ∈ I, ∀ J ⊆ Q, cmi H P (S ∪ J) (piece Q R i) ≤ e) :
    cmi H P S (I.biUnion (piece Q R)) ≤ I.card * e := by
  induction I using Finset.induction_on with
  | empty => simp [cmi]
  | insert i I hi ih =>
    have hI : I.biUnion (piece Q R) ⊆ Q := biUnion_subset.mpr fun _ _ => inter_subset_left
    have h₁ := ih (fun j hj => h j (mem_insert_of_mem hj))
    have h₂ := h i (mem_insert_self _ _) _ hI
    rw [biUnion_insert,union_comm,cmi_chain,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul]
    exact add_le_add h₁ h₂

theorem prior (ν : ProbabilityMeasure (SpinConfiguration 2)) (S P Q : Finset Site) :
    Equator.Prior.cmi ν S P Q = cmi (Equator.Prior.entropy ν) P S Q := by
  rw [Equator.Prior.cmi,cmi,union_comm P S]
  ring

theorem both (ν : ProbabilityMeasure (SpinConfiguration 2)) (hR : 2 ≤ R) (hN : R ≤ N)
    (hp : P ⊆ move a (box N)) (hq : Q ⊆ move b (box N)) (hB : 0 ≤ B) (he : 0 ≤ e)
    (hh : ∀ J ⊆ S ∪ P ∪ Q, Thin J B)
    (h : ∀ x ∈ P, ∀ y ∈ Q, ∀ J ⊆ S ∪ P ∪ Q,
      Equator.Prior.cmi ν J (piece P R x) (piece Q R y) ≤ e) :
    Equator.Prior.cmi ν S P Q ≤ (2*B)^2 * ((N:ℝ)/R)^4 * e := by
  obtain ⟨I,hI,hP,hi⟩ := pack hR hN hp fun J hj =>
    hh J (hj.trans (subset_union_right.trans subset_union_left))
  obtain ⟨K,hK,hQ,hk⟩ := pack hR hN hq fun J hj => hh J (hj.trans subset_union_right)
  have hm : (I.card:ℝ) * (K.card * e) ≤ (2*B)^2 * ((N:ℝ)/R)^4 * e := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul hi hk (by positivity) (by positivity)).trans_eq ?_) he
    ring
  rw [prior,cmi_symm,← hP]
  refine le_trans (sum_right _ I fun x hx A ha => ?_) hm
  rw [cmi_symm,← hQ]
  refine sum_right _ K fun y hy D hd => ?_
  rw [← prior]
  exact h x (hI hx) y (hK hy) _ (union_subset_union (union_subset_union (Subset.refl _) ha) hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Chain
end

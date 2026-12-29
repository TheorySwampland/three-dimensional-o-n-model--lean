module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Information
import Mathlib.Tactic.Linarith

/-! The overlap of the two end readings is the change of their
mutual charge. Adding both shoulders to their corresponding tests
bounds the later charge by three terms on the old conditioning set. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Redundancy

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Set

variable {S : Finset Sweep.Site → ℝ} {L R D T A B P Q : Set ℂ}
    (hl : Sweep.Window L) (hr : Sweep.Window R) (hd : Sweep.Window D) (ht : Sweep.Window T)
    (ha : Sweep.Window A) (hb : Sweep.Window B) (hp : Sweep.Window P) (hq : Sweep.Window Q)

include hl hr hd ht in
theorem identity (S : Finset Sweep.Site → ℝ) :
    charge S T D (L ∪ R) = charge S T (D ∪ R) L + charge S T (D ∪ L) R +
      charge S L D R - charge S L (D ∪ T) R := by
  rw [chain S ht hd hl hr]
  have hr' := chain S hl hd hr ht
  rw [union_comm,chain S hl hd ht hr,charge_symm S L (D ∪ R) T,charge_symm S L D T] at hr'
  linarith only [hr']

variable (hs : Submodular S)

include hs hl hr hd ht ha hb hp hq

theorem expansion
    (hsep : Disjoint (L ∪ (P ∪ A)) (R ∪ (Q ∪ B))) :
    charge S (L ∪ P) (D ∪ T ∪ A ∪ B) (R ∪ Q) ≤
      charge S L (D ∪ T) R + charge S (P ∪ A) (L ∪ D ∪ T) R +
        charge S (Q ∪ B) (R ∪ D ∪ T) (L ∪ (P ∪ A)) := by
  let X := L ∪ P
  let Y := R ∪ Q
  have hx := hl.union hp
  have hy := hr.union hq
  have hk := hd.union ht
  have hfull := chain_left S ha hx hk (hb.union hy)
  have hrest := chain S hx (hk.union ha) hb hy
  have hd₁ : Disjoint A (B ∪ Y) :=
    hsep.mono (subset_union_right.trans subset_union_right) (by unfold Y; grind)
  have hd₂ : Disjoint X B :=
    hsep.mono (by unfold X; grind) (subset_union_right.trans subset_union_right)
  have ha' := charge_nonneg (H := D ∪ T) hs ha (hb.union hy) hd₁
  have hb' := charge_nonneg (H := D ∪ T ∪ A) hs hx hb hd₂
  have hu : charge S (L ∪ P) (D ∪ T ∪ A ∪ B) (R ∪ Q) ≤
      charge S (L ∪ (P ∪ A)) (D ∪ T) (R ∪ (Q ∪ B)) := by
    rw [show L ∪ (P ∪ A) = A ∪ X by unfold X; grind,
      show R ∪ (Q ∪ B) = B ∪ Y by unfold Y; grind,hfull,hrest]
    exact (le_add_of_nonneg_left hb').trans (le_add_of_nonneg_left ha')
  rw [chain S (hl.union (hp.union ha)) hk hr (hq.union hb),
    chain_left S hl (hp.union ha) hk hr,charge_symm S (L ∪ (P ∪ A)) _ (Q ∪ B),
    show D ∪ T ∪ L = L ∪ D ∪ T by grind,
    show D ∪ T ∪ R = R ∪ D ∪ T by grind] at hu
  exact hu

theorem bound
    (hsep : Disjoint (L ∪ (P ∪ A)) (R ∪ (Q ∪ B))) :
    charge S T D (L ∪ R) ≤ charge S T (D ∪ R) L + charge S T (D ∪ L) R +
      charge S L D R - charge S (L ∪ P) (D ∪ T ∪ A ∪ B) (R ∪ Q) +
      charge S (P ∪ A) (L ∪ D ∪ T) R +
      charge S (Q ∪ B) (R ∪ D ∪ T) (L ∪ (P ∪ A)) := by
  rw [identity hl hr hd ht S]
  linarith only [expansion hl hr hd ht ha hb hp hq hs hsep]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Redundancy

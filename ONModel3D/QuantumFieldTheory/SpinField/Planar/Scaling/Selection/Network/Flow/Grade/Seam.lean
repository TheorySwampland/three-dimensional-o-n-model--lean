module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Margin
import Mathlib.Tactic.Linarith

/-! The root of an attached template can delete points from that template but cannot delete a chain from the side it closes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open QFTInfra.Foundation (Point radius)
open Motor
open Finset
open scoped Classical

variable {κ : Type} {F : Frame κ} {r : ℕ}

def Safe (F : Frame κ) (k : Bool) (i : Fin F.ends.count) (p : Hulled) : Prop :=
  ∀ j, Retains p.1 (tip F k i j p)

theorem from_part {w : Family} {S : Set (Sphere × Item)} {q : Sphere}
    (f : Sphere → Item → Item) (i : Fin (each f q (sift S q w)).1) :
    ∃ j, (q,w.2 j) ∈ S ∧ (each f q (sift S q w)).2 i = f q (w.2 j) := by
  let s := univ.filter fun j => (q,w.2 j) ∈ S
  exact ⟨pick s i,(mem_filter.mp (pick_mem s i)).2,rfl⟩

theorem low_center (B : ℝ) (q : Sphere) (x : Item) : (lowItem B q x).center = x.center := by
  rcases x with a|⟨v,u,n⟩
  · rfl
  simp only [lowItem,Sum.map_inr]
  split <;> rfl

theorem high_tip (hf : Fit F) (i : Fin F.ends.count) (j : Fin (word F true i).size)
    (p : Hulled) : p.2.2.val < radius ((tip F true i j p).center - p.2.1) := by
  change p.2.2.val < radius (p.2.1 + p.2.2.val • (F.ends.outer i).point j - p.2.1)
  rw [add_sub_cancel_left,Stress.Geometry.radius_smul p.2.2.property.le]
  exact lt_mul_of_one_lt_right p.2.2.property (one_lt_two.trans (hf.high i j).1)

theorem low_tip (hf : Fit F) (i : Fin F.ends.count) (j : Fin (word F false i).size)
    (p : Hulled) : radius ((tip F false i j p).center - p.2.1) +
      (tip F false i j p).first < p.2.2.val := by
  change radius (p.2.1 + p.2.2.val • (F.ends.inner i).point j - p.2.1) +
    F.ends.unit.val * p.2.2.val < p.2.2.val
  rw [add_sub_cancel_left,Stress.Geometry.radius_smul p.2.2.property.le,mul_comm F.ends.unit.val,
    ← mul_add]
  apply mul_lt_of_lt_one_right p.2.2.property
  have h := le_mul_of_one_le_left F.ends.unit.property.le hf.one
  linarith only [h,hf.low i j,hf.tiny]

theorem safe (hf : Fit F) (hb : 1 < F.ratio.val) {p : Site' r}
    (hw : Legal F.protect F.ratio.val p.1.1.2) (hm : IsMark p.1.1 p.2)
    (k : Bool) (i : Fin F.ends.count) : Safe F k i (half F k p) := by
  cases k with
  | true =>
    intro j a _
    refine Or.inl fun he => ?_
    obtain ⟨b,hb,ha⟩ := from_part (w := p.1.1) (S := lowSet) (q := seam F p)
      (lowItem F.ratio.val) a
    have ht := high_tip hf i j (half F true p)
    rw [← he] at ht
    change (seam F p).2.val < radius (((innerPart F.ratio.val (seam F p) p.1.1).2 a).center -
      (seam F p).1) at ht
    change ((innerPart F.ratio.val (seam F p) p.1.1).2 a) = _ at ha
    rw [ha,low_center] at ht
    exact ht.not_ge ((le_add_of_nonneg_right (p.1.1.2 b).first_pos.le).trans (le_of_lt hb))
  | false =>
    intro j a hh
    change ((half F false p).1.2 a).center ≠ (tip F false i j (half F false p)).center ∨
      ((half F false p).1.2 a).first ≠ (tip F false i j (half F false p)).first
    by_contra! he
    have ht := low_tip hf i j (half F false p)
    rw [← he.1,← he.2] at ht
    obtain ⟨b,hb',ha⟩ := from_part (w := p.1.1) (S := highSet F.ratio.val) (q := seam F p)
      (highItem F.ratio.val F.ratio.property) a
    change ((half F false p).1.2 a) = _ at ha
    rw [ha] at hh ht
    exact ht.not_ge (outside hf.one hb hw hm b hb' hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end

module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentFlip
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelSwitch

/-! The signed sum over a set of tips only sees segments leaving that
set. Reversing a selected connecting segment changes the two signed sums
by opposite units of size two and fixes every other tip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment.Diagram

open Function
open scoped Classical

variable {H : Type} (G : Diagram H) (P : G.Tip → Prop)

section Crossing

variable [Finite H]

/-- Each connecting segment has exactly one tip in the first mark. -/
abbrev Crossing := {x : G.Tip // P x ∧ ¬P (G.mate x)}

def crossingPiece (x : G.Crossing P) : G.Piece := G.piece x.val.val

theorem crossingPiece_injective : Injective (G.crossingPiece P) := by
  intro x y h
  rcases (G.tip_piece_iff y.val x.val).mp h with he | he
  · exact Subtype.ext he
  · exact (y.property.2 (he ▸ x.property.1)).elim

def read (a : G.Orientation) (x : G.Crossing P) : Bool := a.val x.val.val

end Crossing

variable [Fintype H]

def charge (a : G.Orientation) : ℤ :=
  ∑ x : G.Tip with P x, Label.sign (a.val x.val)

theorem charge_compl (a : G.Orientation) :
    G.charge (fun x => ¬P x) a = -G.charge P a := by
  have h : ∑ x : G.Tip, Label.sign (a.val x.val) = 0 := by
    refine Finset.sum_involution (fun x _ => G.mate x) ?_ (fun x _ _ => G.mate_ne x)
      (fun _ _ => Finset.mem_univ _) (fun x _ => G.mate_invol x)
    intro x _
    rw [G.mate_value,Label.sign_not,add_neg_cancel]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P] at h
  unfold charge
  refine Eq.trans ?_ (eq_neg_of_add_eq_zero_right h)
  apply Finset.sum_congr
  · ext x
    simp
  · exact fun _ _ => rfl

theorem charge_eq_divergence (a : G.Orientation) :
    G.charge P a = Segment.divergence (G.read P a) := by
  let s := Finset.univ.filter P
  let t := fun x => P (G.mate x)
  have h : ∑ x ∈ s with t x, Label.sign (a.val x.val) = 0 := by
    refine Finset.sum_involution (fun x _ => G.mate x) ?_ (fun x _ _ => G.mate_ne x)
      ?_ (fun x _ => G.mate_invol x)
    · intro x _
      rw [G.mate_value,Label.sign_not,add_neg_cancel]
    · intro x hx
      simp only [s,t,Finset.mem_filter,Finset.mem_univ,true_and,G.mate_invol x] at hx ⊢
      exact hx.symm
  rw [charge,← Finset.sum_filter_add_sum_filter_not s t,h,zero_add]
  exact Finset.sum_subtype (p := fun x => P x ∧ ¬P (G.mate x)) _
    (fun _ => by simp [s,t]) (fun x => Label.sign (a.val x.val))

theorem charge_flip (a : G.Orientation) (x : G.Tip) (hx : P x) (hy : ¬P (G.mate x)) :
    G.charge P (G.flip (G.piece x.val) a) = G.charge P a - 2 * Label.sign (a.val x.val) := by
  have hm : x ∈ Finset.univ.filter P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
  have hs : G.charge P (G.flip (G.piece x.val) a) - G.charge P a =
      -(2 * Label.sign (a.val x.val)) := by
    unfold charge
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem x hm]
    · rw [G.flip_apply,ite_eq_left rfl,Label.sign_not]
      omega
    · intro y hmem hne
      have hk : G.piece y.val ≠ G.piece x.val := by
        intro h
        rcases (G.tip_piece_iff x y).mp h with e | e
        · exact hne e
        · exact hy (e ▸ (Finset.mem_filter.mp hmem).2)
      rw [G.flip_apply,ite_eq_right hk,sub_self]
  omega

theorem charge_flip_off (a : G.Orientation) (x : G.Tip) (hx : ¬P x) (hy : ¬P (G.mate x)) :
    G.charge P (G.flip (G.piece x.val) a) = G.charge P a := by
  apply Finset.sum_congr rfl
  intro y hmem
  have hk : G.piece y.val ≠ G.piece x.val := by
    intro h
    have hp := (Finset.mem_filter.mp hmem).2
    rcases (G.tip_piece_iff x y).mp h with rfl | rfl
    · exact hx hp
    · exact hy hp
  rw [G.flip_apply,ite_eq_right hk]

/-- Select the segment using only the diagram. No condition is imposed
on other exposed tips, which may include ends on an exterior boundary. -/
theorem selected_charge (Q : G.Tip → Prop) (hd : ∀ x, P x → ¬Q x)
    (h : G.Joins P Q) (a : G.Orientation) :
    let x := G.select P Q h
    let b := G.flip (G.piece x.val) a
    let s := Label.sign (a.val x.val)
    (s = 1 ∨ s = -1) ∧
      G.charge P b = G.charge P a - 2 * s ∧ G.charge Q b = G.charge Q a + 2 * s := by
  let x := G.select P Q h
  obtain ⟨hx,hy⟩ := G.select_spec P Q h
  have hy' : ¬P (G.mate x) := fun hp => hd _ hp hy
  refine ⟨?_,G.charge_flip P a x hx hy',?_⟩
  · exact (show Label.sign (a.val x.val) = 1 ∨ Label.sign (a.val x.val) = -1 from
      by cases a.val x.val <;> decide)
  · have hh := G.charge_flip Q a (G.mate x) hy (by rw [G.mate_invol]; exact hd _ hx)
    rw [G.piece_mate,G.mate_value,Label.sign_not,mul_neg,sub_neg_eq_add] at hh
    exact hh

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment.Diagram
end

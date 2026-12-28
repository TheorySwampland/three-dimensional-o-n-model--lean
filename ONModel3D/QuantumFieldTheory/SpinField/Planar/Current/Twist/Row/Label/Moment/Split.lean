module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Exchange
import Mathlib.Tactic.Abel

/-! Track labelled choices of the two exchanges through both outputs.
A selected auxiliary cancels. A selected original site is demoted on
one copy and becomes a double on the other. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

open NonGaussian.Bridge Arm Occupation
open StatisticalMechanics.PhaseDiagram XY

variable {I : Type} {X Y W H D T U N : List I} {i j : I}

theorem split_labels (h : (X++Y).Perm (W++T)) :
    ∃ A B L R, X.Perm (A++L) ∧ Y.Perm (B++R) ∧ W.Perm (A++B) ∧ T.Perm (L++R) := by
  classical
  induction W generalizing X Y with
  | nil => exact ⟨[],[],X,Y,.refl _,.refl _,.refl _,h.symm⟩
  | cons x W ih =>
    rw [List.cons_append] at h
    rcases List.mem_append.mp (h.mem_iff.mpr List.mem_cons_self) with hx | hx
    · have hp := List.perm_cons_erase hx
      have he : (X.erase x ++ Y).Perm (W++T) :=
        List.Perm.cons_inv ((hp.append_right Y).symm.trans h)
      obtain ⟨A,B,L,R,hA,hB,hw,ht⟩ := ih he
      exact ⟨x::A,B,L,R,hp.trans (hA.cons x),hB,hw.cons x,ht⟩
    have hp := List.perm_cons_erase hx
    have he : (X++Y.erase x).Perm (W++T) :=
      List.Perm.cons_inv (((hp.append_left X).trans List.perm_middle).symm.trans h)
    obtain ⟨A,B,L,R,hA,hB,hw,ht⟩ := ih he
    exact ⟨A,x::B,L,R,hA,hp.trans (hB.cons x),(hw.cons x).trans List.perm_middle.symm,ht⟩

structure Selection (X U W : List I) (i j : I) where
  marked : List I
  retired : List I
  added : List I
  plain : List I
  aux : List I
  extra : List I
  original : X.Perm (marked++plain)
  auxiliary : U.Perm (retired++aux)
  external : W.Perm (added++extra)
  chosen : [i,j].Perm ((marked++retired)++added)

theorem select (h : (X++U++W).Perm (i::j::T)) : Nonempty (Selection X U W i j) := by
  obtain ⟨A,B,L,R,hA,hB,hw,_⟩ := split_labels (W := [i,j]) (T := T) h
  obtain ⟨C,E,M,N,hC,hE,ha,_⟩ := split_labels hA
  exact ⟨C,E,B,M,N,R,hC,hE,hB,hw.trans (ha.append_right B)⟩

theorem label_perm (h : X.Perm Y) : labels X = labels Y :=
  (h.map evaluation).prod_eq

def leftWord (X Y W N : List I) :=
  (labels X / labels Y)^2 * labels W / labels N

local macro "label_eq" : tactic =>
  `(tactic| (apply Additive.ofMul.injective
             simp only [ofMul_mul,ofMul_div,ofMul_pow,ofMul_one,ofMul_inv]
             abel))

theorem Selection.source_eq (s : Selection X U W i j) (Y N : List I) :
    source X Y W N i j =
      leftWord s.plain Y (s.marked++s.extra) (s.retired++N) := by
  have ht := label_perm s.chosen
  simp only [labels_join,labels_cons,labels_nil,mul_one] at ht
  rw [source,leftWord,label_perm s.original,label_perm s.external,ht]
  simp only [labels_join]
  label_eq

theorem Selection.receiver_eq (s : Selection X U W i j) (y v : I) :
    receiver X U y v i j =
      labels (s.marked++s.marked++(s.plain++s.added)) /
        (labels s.aux * (evaluation y * evaluation v)) := by
  have ht := label_perm s.chosen
  simp only [labels_join,labels_cons,labels_nil,mul_one] at ht
  rw [receiver,label_perm s.original,label_perm s.auxiliary,ht]
  simp only [labels_join]
  label_eq

theorem Selection.size (s : Selection X U W i j) (h : U.length = X.length) :
    (s.marked++s.marked++(s.plain++s.added)).length = s.aux.length + 2 := by
  have h₁ := s.original.length_eq
  have h₂ := s.auxiliary.length_eq
  have h₃ := s.chosen.length_eq
  simp only [List.length_append,List.length_cons,List.length_nil] at h₁ h₂ h₃ ⊢
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

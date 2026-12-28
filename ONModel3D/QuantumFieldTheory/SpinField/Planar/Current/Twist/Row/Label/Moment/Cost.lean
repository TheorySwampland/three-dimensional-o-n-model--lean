module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Trim
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Removing unobserved ordinary and doubled legs while leaving a sector
with a prescribed number of negative labels. No cost is assessed on
the retained sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

section

open NonGaussian.Bridge Sector
open Occupation (unit counts double)
open Scaling.Thermal.Length.Arrival (four)

variable {I E : Type} {T N W : List I} {a b : I}

def Stock (N W : List I) := ∃ R, N.Perm (W++R)

theorem Stock.refl (L : List I) : Stock L L := ⟨[],by simpa only [List.append_nil] using List.Perm.refl L⟩

theorem Stock.trans (h : Stock N W) (k : Stock W T) : Stock N T := by
  obtain ⟨X,hX⟩ := h
  obtain ⟨Y,hY⟩ := k
  exact ⟨Y++X, by rw [← List.append_assoc]; exact hX.trans (hY.append_right X)⟩

theorem Stock.tail (h : N.Perm (T++W)) : Stock N W :=
  ⟨T, h.trans List.perm_append_comm⟩

theorem Stock.mem (h : Stock N W) (ha : a ∈ W) : a ∈ N := by
  obtain ⟨X,hX⟩ := h
  exact hX.mem_iff.mpr (List.mem_append_left _ ha)

variable [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) {q : I → ℝ} {A B K : ℝ} {k : ℕ} (p : I → ℕ)

private theorem bound_at (W : List I) (hk : 0 ≤ K)
    (h : residual G q p (bundle W) ≤ K) :
    residual G q p (bundle W) ≤ W.length.factorial * K := by
  exact h.trans (le_mul_of_one_le_left hk (by exact_mod_cast Nat.factorial_pos W.length))

theorem cost_double (hq : 0 ≤ q) (hu : q ≤ 1) (hk : 0 ≤ K) (hb : 0 ≤ B)
    (Y : List I) (hB : ∀ x ∈ Y, ∀ a b, Stock N [a,b] → four G x x a b q ≤ B)
    (h : ∀ R, Stock N R → R.length = k → residual G q p (bundle R) ≤ K)
    (hs : Stock N W) (hw : W.length = 2 * Y.length + k) :
    residual G q (p + counts Y) (bundle W) ≤ W.length.factorial * (B^Y.length * K) := by
  induction Y generalizing W with
  | nil =>
    simp only [List.length_nil,mul_zero,zero_add] at hw
    rw [counts,add_zero,List.length_nil,pow_zero,one_mul]
    exact bound_at G p W hk (h _ hs hw)
  | cons x Y ih =>
    have hl : W.length = (2*Y.length+k)+1+1 := by rw [hw,List.length_cons]; omega
    rw [counts, double, show p + (unit x + unit x + counts Y) =
      p + counts Y + unit x + unit x by abel]
    refine le_trans (trim_two G _ _ _ hq hu
      (show 0 ≤ (((2*Y.length+k).factorial : ℝ) * (B^Y.length*K)) by positivity) hb ?_ ?_) ?_
    · exact fun a b R hp => hB x List.mem_cons_self a b (hs.trans ⟨R,hp⟩)
    · intro a b R hp
      have hr : R.length = 2*Y.length+k := by
        have ht := hp.length_eq
        simp only [List.length_cons] at ht
        omega
      have hi := ih (fun u hu => hB u (List.mem_cons_of_mem _ hu))
        (hs.trans (Stock.tail (T := [a,b]) hp)) hr
      rwa [hr] at hi
    rw [hl,Nat.add_sub_cancel,List.length_cons,pow_succ,Nat.factorial_succ,
      Nat.factorial_succ (2 * Y.length+k)]
    push_cast
    exact le_of_eq (by ring)

theorem cost (hq : 0 ≤ q) (hu : q ≤ 1) (hk : 0 ≤ K) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (X Y : List I) (hA : ∀ x ∈ X, ∀ a ∈ N, response G q x a ≤ A)
    (hB : ∀ x ∈ Y, ∀ a b, Stock N [a,b] → four G x x a b q ≤ B)
    (h : ∀ R, Stock N R → R.length = k → residual G q p (bundle R) ≤ K)
    (hs : Stock N W) (hw : W.length = X.length + 2 * Y.length + k) :
    residual G q (p + counts Y + bundle X) (bundle W) ≤
      W.length.factorial * (A^X.length * B^Y.length * K) := by
  induction X generalizing W with
  | nil =>
    simp only [List.length_nil,zero_add] at hw
    rw [bundle,add_zero,List.length_nil,pow_zero,one_mul]
    exact cost_double G p hq hu hk hb Y hB h hs hw
  | cons x X ih =>
    have hl : W.length = (X.length+2*Y.length+k)+1 := by rw [hw,List.length_cons]; omega
    rw [bundle,show p + counts Y + (unit x + bundle X) =
      p + counts Y + bundle X + unit x by abel]
    refine le_trans (trim_one G _ _ _ hq
      (show 0 ≤ (((X.length+2*Y.length+k).factorial : ℝ) * (A^X.length*B^Y.length*K)) by
        positivity) (A := A) ?_ ?_) ?_
    · exact fun a ha => hA x List.mem_cons_self a (hs.mem ha)
    · intro a R hp
      have hr : R.length = X.length+2*Y.length+k := by
        have ht := hp.length_eq
        rw [List.length_cons] at ht
        omega
      have hi := ih (fun u hu => hA u (List.mem_cons_of_mem _ hu))
        (hs.trans (Stock.tail (T := [a]) hp)) hr
      rwa [hr] at hi
    rw [hl,List.length_cons,pow_succ,Nat.factorial_succ]
    push_cast
    exact le_of_eq (by ring)

end

section
open NonGaussian.Bridge Occupation

variable {I : Type} {D T U R : List I} {x y : I}

def group (D T : List I) := D ++ D ++ T

theorem group_one (h : (group D T).Perm (x::R)) :
    (∃ E, D.Perm (x::E) ∧ R.Perm (x::group E T)) ∨
    (∃ L, T.Perm (x::L) ∧ R.Perm (group D L)) := by
  classical
  have hx := h.mem_iff.mpr List.mem_cons_self
  simp only [group,List.mem_append,or_self] at hx
  rcases hx with hx | hx
  · have hp := List.perm_cons_erase hx
    have hc : (group D T).Perm (x::x::group (D.erase x) T) := by
      refine ((hp.append hp).append_right T).trans ?_
      exact ((List.perm_middle.cons x).append_right T)
    exact .inl ⟨_, hp, (h.symm.trans hc).cons_inv⟩
  have hp := List.perm_cons_erase hx
  have hc : (group D T).Perm (x::group D (T.erase x)) :=
    (hp.append_left (D++D)).trans List.perm_middle
  exact .inr ⟨_, hp, (h.symm.trans hc).cons_inv⟩

theorem group_two (h : (group D T).Perm (x::y::R)) :
    (x = y ∧ ∃ E, D.Perm (x::E) ∧ R.Perm (group E T)) ∨
    (∃ A B E L, D.Perm (A++E) ∧ T.Perm (B++L) ∧ [x,y].Perm (A++B) ∧
      R.Perm (A++group E L)) := by
  classical
  rcases group_one h with ⟨E,hE,hR⟩ | ⟨L,hL,hR⟩
  · by_cases he : x = y
    · subst y
      exact .inl ⟨rfl,E,hE,hR.cons_inv⟩
    have hx : x ∈ R := (List.mem_cons.mp
      (hR.mem_iff.mpr List.mem_cons_self)).resolve_left he
    have hp := List.perm_cons_erase hx
    have ht : (group E T).Perm (y :: R.erase x) :=
      (hR.symm.trans ((hp.cons y).trans (.swap ..))).cons_inv
    rcases group_one ht with ⟨F,hF,hu⟩ | ⟨L,hL,hu⟩
    · exact .inr ⟨[x,y],[],F,T,hE.trans (hF.cons _),.refl _,.refl _,
        hp.trans (hu.cons _)⟩
    exact .inr ⟨[x],[y],E,L,hE,hL,.refl _,hp.trans (hu.cons _)⟩
  rcases group_one hR.symm with ⟨E,hE,hu⟩ | ⟨M,hM,hu⟩
  · exact .inr ⟨[y],[x],E,L,hE,hL,.swap ..,hu⟩
  exact .inr ⟨[],[x,y],D,M,.refl _,hL.trans (hM.cons _),.refl _,hu⟩

variable [DecidableEq I]

theorem bundle_twice (D : List I) : bundle D + bundle D = counts D := by
  induction D with
  | nil => rw [bundle,counts,zero_add]
  | cons x D ih =>
    rw [bundle,counts,double,← ih]
    abel

theorem bundle_group (A D T : List I) :
    bundle (A++group D T) = bundle A + counts D + bundle T := by
  rw [group,bundle_append,bundle_append,bundle_append,bundle_twice,add_assoc]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

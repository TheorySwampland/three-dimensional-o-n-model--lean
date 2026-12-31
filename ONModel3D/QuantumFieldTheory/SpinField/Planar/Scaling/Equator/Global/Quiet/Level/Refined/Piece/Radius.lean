module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Clearance.Choice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Localize one arm by a bounded number of small balls.
Their radii can be chosen successively, without losing the
separation in the space of supporting circles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Piece

open Set Metric Clearance
open scoped Topology Classical

variable {s R : ℝ} {i j : ℂ × ℝ} {K J L : Finset (ℂ × ℝ)} {n m : ℕ}
    {P : Finset ℂ} {p z : ℂ} {N S T : Set ℂ}

def center (p : ℂ) (s : ℝ) (z : ℂ) := p + s • z

theorem radius (f : Fine s (width m) R) (hw : s^4 ≤ width m*(s/8))
    (hk : K.card ≤ m) :
    ∃ r ∈ Ioo (s/64) (3*s/128), ∀ i ∈ K, s^4 ≤ |r-i.2| := by
  have hs := f.pos
  have hm : Fintype.card ↥K ≤ count m := by
    rw [Fintype.card_coe]
    unfold count
    omega
  obtain ⟨r,hr,h⟩ := select hm (show 0 < s/8 by positivity)
    (P := fun i r => |r-i.val.2| < s^4) (by
      intro i x y hx hy
      rw [abs_le]
      constructor <;> linarith only [hw,abs_lt.mp hx,abs_lt.mp hy,pow_pos hs 4])
  exact ⟨r,⟨by linarith only [hr.1],by linarith only [hr.2]⟩,
    fun i hi => le_of_not_gt (h ⟨i,hi⟩)⟩

theorem add_circle (f : Fine s (width m) R) (hw : s^4 ≤ width m*(s/8))
    (h : Family K s R n) (hi : i.2 ∈ Ioo (s/64) (3*s/128))
    (he : ∀ j ∈ K, s^4 ≤ |i.2-j.2|) :
    Family (insert i K) s R (n+1) := by
  have hs := f.pos
  refine ⟨(Finset.card_insert_le ..).trans (Nat.add_le_add_right h.count _),?_,?_,?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · linarith only [hw,hi.1,hs,mul_le_mul_of_nonneg_right f.narrow hs.le]
    exact h.lower _ hj
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · linarith only [f.small,hi.2,f.radius]
    exact h.upper _ hj
  have hl : ∀ j ∈ K, s^4 ≤ dist i j := by
    intro j hj
    rw [Prod.dist_eq,Real.dist_eq]
    exact le_max_of_le_right (he j hj)
  intro j hj k hk hn
  rcases Finset.mem_insert.mp hj with h₁|h₁
  · subst j
    exact hl _ ((Finset.mem_insert.mp hk).resolve_left hn.symm)
  rcases Finset.mem_insert.mp hk with h₂|h₂
  · rw [h₂,dist_comm]
    exact hl _ h₁
  exact h.gap _ h₁ _ h₂ hn

structure Pads (p : ℂ) (s : ℝ) (P : Finset ℂ) (J : Finset (ℂ × ℝ)) : Prop where
  count : J.card ≤ P.card
  size : ∀ i ∈ J, i.2 ∈ Ioo (s/64) (3*s/128)
  placed : ∀ z ∈ P, ∃ i ∈ J, i.1 = center p s z

theorem pads (f : Fine s (width m) R) (hw : s^4 ≤ width m*(s/8))
    (h : Family K s R n) (hm : n + P.card ≤ m) (p : ℂ) :
    ∃ J, Pads p s P J ∧ Family (K ∪ J) s R (n+P.card) := by
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨∅,⟨le_rfl,by simp,by simp⟩,?_⟩
    simpa using h
  | insert z P hz ih =>
    rw [Finset.card_insert_of_notMem hz] at hm ⊢
    obtain ⟨J,v,g⟩ := ih (by omega)
    obtain ⟨r,hr,he⟩ := radius f hw (g.count.trans (by omega))
    let i := (center p s z,r)
    refine ⟨insert i J,⟨?_,?_,?_⟩,?_⟩
    · rw [Finset.card_insert_of_notMem hz]
      exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right v.count _)
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hr
      exact v.size _ hj
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl|hq
      · exact ⟨i,Finset.mem_insert_self ..,rfl⟩
      obtain ⟨j,hj,hj'⟩ := v.placed _ hq
      exact ⟨j,Finset.mem_insert_of_mem hj,hj'⟩
    rw [Finset.union_insert,← Nat.add_assoc]
    exact add_circle f hw g hr he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Piece

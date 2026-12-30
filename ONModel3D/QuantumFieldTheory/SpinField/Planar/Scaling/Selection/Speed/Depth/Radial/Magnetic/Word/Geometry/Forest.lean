module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Wall
import Mathlib.Tactic.NormNum

/-! All ordinary words and Gram entries produced by the cut expansion
have the common positive separation margin. The assertion is uniform
in the number of branches and marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry

open Network Diagram Cut
open QFTInfra.Foundation (Point radius)
open Finset
open scoped Classical
open Filter
open Stress.Insertion.Radial (Word)
open scoped Topology

variable {s : Shape} {A B ε : ℝ} {x : Data s}
    {u v : Atom s} {w z : Multiset (Atom s)} {t : Point 2} {r : ℝ}
    {κ : Type} [Fintype κ] {a b : ℝ}
    {c : κ → Eliminate.Label a b →₀ ℝ} {d : κ → Mobius.Table.Outside →₀ ℝ}
    (h : Margin ε c d) (Δ : ℝ) {P : Program (Atom s) (Key s κ)}

def room (B ε : ℝ) (x : Data s) (i : Branch s) :=
  Inside B ε x (center x (first i)) (size B x (last i))

omit [Fintype κ] in
theorem merge {p : Option (Branch s)} {U : Branch s → Program (Atom s) (Key s κ)}
    {f : Atom s → Prop} (hx : Valid A B x) (hA : 1 < A) (hB : A^2 < B) (he : 0 ≤ ε)
    (h : ∀ i ∈ Forest.children A B x univ p, Guard B ε x (U i) (room B ε x i))
    (h' : ∀ i ∈ Forest.children A B x univ p, ∀ z, room B ε x i z → f z) :
    Guard B ε x (Scheme.merge (Forest.children A B x univ p) U) f := by
  let D := Forest.children A B x univ p
  have hp := (sq_nonneg A).trans_lt hB
  refine Guard.join (F := fun i : D => room B ε x i.val) (fun i => h i.val i.property)
    hp he ?_ (fun i => h' i.val i.property)
  intro i j hij u v hu hv
  have hm := Forest.sibling_margin hx hA hB i.property j.property
    (fun he => hij (Subtype.ext he)) hA.le hA.le
  rw [one_mul,one_mul] at hm
  exact Inside.apart hu hv hm

namespace Margin

include h

theorem branch (hx : Valid A B x) (hA : 2 ≤ A) (hB : A^2 < B) (hb : b ≤ 1/4)
    (j : Branch s) : Guard B ε x ((scheme Δ c d s).branch A B x j) (room B ε x j) := by
  let S := scheme Δ c d s
  have ha : 1 < A := one_lt_two.trans_le hA
  have hp : 1 ≤ B := (one_le_pow₀ ha.le).trans hB.le
  have hs : 0 < B := zero_lt_one.trans_le hp
  suffices hg : ∀ n, ∀ i : Branch s, (Forest.subtree A B x univ i).card ≤ n →
      Guard B ε x (S.branch A B x i) (room B ε x i) from hg _ j le_rfl
  intro n
  induction n with
  | zero =>
    intro i hi
    have hi' : i ∈ Forest.subtree A B x univ i :=
      Forest.mem_subtree.mpr ⟨mem_univ _,Or.inl rfl⟩
    exact (not_lt_of_ge hi (card_pos.mpr ⟨i,hi'⟩)).elim
  | succ n ih =>
    intro i hi
    rw [S.branch_eq ha hB x]
    cases i with
    | inl i =>
      rw [Scheme.step]
      refine Guard.word ⟨?_,by simp,?_⟩ ?_
      · intro u hu
        obtain rfl := Multiset.mem_singleton.mp hu
        exact trivial
      · intro u hu v hv huv
        exact (huv ((Multiset.mem_singleton.mp hu).trans (Multiset.mem_singleton.mp hv).symm)).elim
      intro u hu
      obtain rfl := Multiset.mem_singleton.mp hu
      change radius ((x.1 i).1 - (x.1 i).1) + ε * (x.1 i).2.1.val ≤ (x.1 i).2.1.val
      have hz : radius (0 : Point 2) = 0 := by simp [radius]
      rw [sub_self,hz,zero_add]
      exact mul_le_of_le_one_left (x.1 i).2.1.property.le (h.small.trans (by norm_num))
    | inr i =>
      let D := Forest.children A B x univ (some (.inr i))
      have hm : Guard B ε x (Scheme.merge D (S.branch A B x))
          (Inside B ε x (x.2 i).1 (scale B x i 0 / 2)) := by
        refine merge hx ha hB h.positive.le (fun k hk =>
          ih k (Nat.le_of_lt_succ ((Forest.child_subtree_card_lt ha hB hk).trans_le hi))) ?_
        intro k hk _ hu
        refine Inside.place hu (le_trans ?_ (div_le_div_of_nonneg_left
          (Diagram.positive hs x (first (.inr i))).le two_pos hA))
        exact (add_le_add_right (le_mul_of_one_le_left (Diagram.positive hs x (last k)).le ha.le) _).trans
          (Forest.child_margin ha hB hk).le
      rw [Scheme.step]
      refine (h.packet Δ hp hb i _ le_rfl hm).mono fun _ hu => Inside.mono hu ?_
      change scale B x i (s.2.2 i) / 2 ≤ scale B x i (s.2.2 i)
      exact half_le_self (scale_pos hs _ _ _).le

theorem program (hx : Valid A B x) (hA : 2 ≤ A) (hB : A^2 < B) (hb : b ≤ 1/4) :
    Guard B ε x ((scheme Δ c d s).program A B x) (fun _ => True) :=
  merge hx (one_lt_two.trans_le hA) hB h.positive.le (fun i _ => h.branch Δ hx hA hB hb i)
    fun _ _ _ _ => trivial

end Margin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry
end

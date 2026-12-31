module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Dyson.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Word.Trace
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-! Insert one distinguished reading repeatedly among fixed
observations. A tie at the leading angle is resolved in favor of
the fixed observation, so the two expressions at a crossing agree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Insert

open Critical
open Dyson (Word Valid)
open Real

variable {ι : Type*}

def copies (i : ι) (k : Word) := k.map fun p => (p.1,i)

def combine (i : ι) (l : List (ℝ × ι)) (k : Word) :=
  List.merge l (copies i k) fun p q => decide (p.1 ≤ q.1)

variable {a t : ℝ} {l : List (ℝ × ι)} {k : Word} {j : ι}

theorem combine_nil (i : ι) (l : List (ℝ × ι)) : combine i l [] = l := by
  simp [combine,copies]

theorem combine_left (i : ι) (hk : Valid a k) :
    combine i ((a,j)::l) k = (a,j) :: combine i l k := by
  cases k with
  | nil => rw [combine_nil,combine_nil]
  | cons p k =>
    have hp := (hk.room p (List.mem_cons_self ..)).1
    unfold combine copies
    rw [List.map_cons,List.cons_merge_cons_pos _ _ _ (by simpa using hp)]

theorem combine_right (i : ι) (h : ∀ p ∈ l, t < p.1) (k : Word) :
    combine i l ((t,())::k) = (t,i) :: combine i l k := by
  cases l with
  | nil => simp [combine,copies]
  | cons p l =>
    have hp := not_le.mpr (h p (List.mem_cons_self ..))
    unfold combine copies
    rw [List.map_cons,List.cons_merge_cons_neg _ _ _ (by simpa using hp)]

theorem ordered (i : ι) (hl : Ordered l) (hk : Ordered k) :
    Ordered (combine i l k) := by
  have hc : Ordered (copies i k) := by
    constructor
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact hk.1 q hq
    rw [copies,List.pairwise_map]
    exact hk.2
  refine ⟨fun p hp => (List.mem_merge.mp hp).elim (hl.1 p) (hc.1 p),?_⟩
  unfold combine
  simpa using List.pairwise_merge (le := fun a b : ℝ × ι => decide (a.1 ≤ b.1))
    (fun _ _ _ h₁ h₂ => decide_eq_true (le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂)))
    (fun a b => by simpa using le_total a.1 b.1) l (copies i k)
    (by simpa using hl.2) (by simpa using hc.2)

theorem below (i : ι) (hl : ∀ p ∈ l, p.1 < π) (hk : Valid a k) :
    ∀ p ∈ combine i l k, p.1 < π := by
  intro p hp
  rcases List.mem_merge.mp hp with h|h
  · exact hl _ h
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  exact (hk.room q hq).2

theorem product {α : Type*} [CommMonoid α] (i : ι) (l : List (ℝ × ι)) (k : Word)
    (f : ℝ × ι → α) :
    ((combine i l k).map f).prod = (l.map f).prod * (k.map fun p => f (p.1,i)).prod := by
  unfold combine
  rw [((List.merge_perm_append _).map f).prod_eq,List.map_append,List.prod_append,copies,List.map_map]
  rfl

theorem charge (c : ι → ℝ) (i : ι) (l : List (ℝ × ι)) (k : Word) :
    Level.cost c (combine i l k) = Level.cost c l * Dyson.price (c i) k :=
  product i l k (fun p => c p.2)

theorem factor (X : ι → Field 2 → ℝ) (i : ι) (l : List (ℝ × ι)) (k : Word) (w : Field 2) :
    angleProduct X (combine i l k) w = angleProduct X l w * Dyson.factor (X i) k w :=
  product i l k (fun p => X p.2 (tiltField p.1 w))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Insert
end

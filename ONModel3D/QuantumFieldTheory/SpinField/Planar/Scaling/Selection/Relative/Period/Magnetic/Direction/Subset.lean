module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Scale
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Embedding

/-! Split an ordered word by a subset of its positions. The letter
at the front belongs to exactly one of the two subwords. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Direction

open Finset Selection.Scale

variable {ι Y : Type} {n : ℕ}

def pick (w : Fin n → ι) (s : Finset (Fin n)) : List ι := s.sort.map w

def raise (s : Finset (Fin n)) := s.map (Fin.succEmb n)

@[simp] theorem succ_mem_raise (i : Fin n) (s : Finset (Fin n)) :
    i.succ ∈ raise s ↔ i ∈ s := by
  simp [raise]

@[simp] theorem zero_notMem_raise (s : Finset (Fin n)) : 0 ∉ raise s := by
  simp [raise]

theorem compl_raise (s : Finset (Fin n)) : (raise s)ᶜ = insert 0 (raise sᶜ) := by
  ext i
  cases i using Fin.cases <;> simp

theorem compl_insert (s : Finset (Fin n)) : (insert 0 (raise s))ᶜ = raise sᶜ := by
  rw [← compl_compl s,← compl_raise,compl_compl,compl_compl]

theorem pick_raise (w : Fin (n+1) → ι) (s : Finset (Fin n)) :
    pick w (raise s) = pick (fun i => w i.succ) s := by
  have hs : StrictMonoOn (Fin.succEmb n) s := fun _ _ _ _ h => Fin.succ_lt_succ_iff.mpr h
  rw [pick,raise,← hs.map_finsetSort,List.map_map]
  rfl

theorem pick_insert (w : Fin (n+1) → ι) (s : Finset (Fin n)) :
    pick w (insert 0 (raise s)) = w 0 :: pick (fun i => w i.succ) s := by
  rw [← pick_raise w s,pick,sort_insert _ (fun _ _ => Fin.zero_le _) (zero_notMem_raise s)]
  rfl

private def split (n : ℕ) : Bool × Finset (Fin n) ≃ Finset (Fin (n+1)) where
  toFun p := if p.1 then insert 0 (raise p.2) else raise p.2
  invFun s := (decide (0 ∈ s),univ.filter fun i => i.succ ∈ s)
  left_inv := by
    rintro ⟨b,s⟩
    cases b <;> apply Prod.ext
    · simp
    · ext; simp
    · simp
    · ext; simp
  right_inv := by
    intro s
    ext i
    cases i using Fin.cases <;> by_cases h : (0 : Fin (n+1)) ∈ s <;> simp [h]

theorem sum_split [AddCommMonoid Y] (f : Finset (Fin (n+1)) → Y) :
    ∑ s, f s = (∑ s : Finset (Fin n), f (insert 0 (raise s))) + ∑ s : Finset (Fin n), f (raise s) := by
  rw [← Equiv.sum_comp (split n) f,Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

theorem sum_blocks [AddCommMonoid Y] (f : Finset (Fin (n+1)) → Y) (hf : f ∅ = 0) :
    ∑ s, f s = ∑ j : Fin (n+1), ∑ s : Block j, f s.val := by
  rw [← powerset_univ,sum_powerset,card_univ,Fintype.card_fin,sum_range_succ']
  simp only [powersetCard_zero,sum_singleton,hf,add_zero]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  exact (sum_attach (powersetCard (j.val+1) (univ : Finset (Fin (n+1)))) f).symm

theorem pick_of_card (w : Fin n → ι) {s : Finset (Fin n)} {k : ℕ} (h : s.card = k) :
    pick w s = List.ofFn (w ∘ s.orderEmbOfFin h) := by
  rw [pick,← s.listMap_orderEmbOfFin_finRange h,List.map_map,List.ofFn_eq_map]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Direction
end

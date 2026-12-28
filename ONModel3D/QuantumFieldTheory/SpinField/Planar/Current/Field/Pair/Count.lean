module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Cut
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! Local and product counts with fixed source signs. Each external
charge of size twice k is assigned to k distinct segments, with both
orders for the two half-edges of each segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair

open StatisticalMechanics.PhaseDiagram.XY.Current.Label
open scoped Classical

abbrev Tag (k : ℕ) := Fin k × Bool

def reverse (k : ℕ) : Pairing (Tag k) :=
  ⟨fun j => (j.1,!j.2),fun j => by simp,fun j => by rcases j with ⟨i,b⟩; cases b <;> simp⟩

variable {H : Type} {k : ℕ}

abbrev Position (p : Pairing H) (k : ℕ) :=
  {e : Tag k ↪ H // ∀ j, p.val (e j) = e ((reverse k).val j)}

def respects (a : H → Bool) (b : Bool) (p : Pairing H) (e : Position p k) : Prop :=
  fits a b (τ := reverse k) ⟨(p,e.val),e.property⟩

def split (k : ℕ) (a : H → Bool) (b : Bool) :
    Chosen (reverse k) a b ≃ (Σ p : Pairing H, {e : Position p k // respects a b p e}) where
  toFun z := ⟨z.val.val.1,⟨z.val.val.2,z.val.property⟩,z.property⟩
  invFun z := ⟨⟨(z.1,z.2.val.val),z.2.val.property⟩,z.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def source (k : ℕ) (b : Bool) : ℤ := (k:ℤ) * 2 * sign b

variable [Fintype H] [DecidableEq H]

omit [DecidableEq H] in
theorem extended_iff (k : ℕ) (a : H → Bool) (b : Bool) :
    Balanced (extend a b : H ⊕ Tag k → Bool) ↔
      source k b + (∑ i, sign (a i)) = 0 := by
  rw [balanced_iff_sum_zero,Fintype.sum_sum_type]
  simp only [extend,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,
    Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,
    Nat.cast_ofNat,source]
  rw [add_comm]

def localFactor (H : Type) [Fintype H] (k : ℕ) : ℝ :=
  ((Fintype.card H / 2 + k).factorial:ℝ)

theorem factor_pos (H : Type) [Fintype H] (k : ℕ) : 0 < localFactor H k :=
  Nat.cast_pos.mpr (Nat.factorial_pos _)

theorem local_count (k : ℕ) (a : H → Bool) (b : Bool) :
    (∑ p : Pairing H, ∑ e : Position p k, if respects a b p e then (1:ℝ) else 0) =
      if source k b + (∑ i, sign (a i)) = 0 then localFactor H k else 0 := by
  have h := card_chosen (reverse k) a b
  rw [Fintype.card_congr (split k a b),Fintype.card_sigma] at h
  simp only [extended_iff] at h
  rw [
    Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,mul_comm k,
    Nat.add_mul_div_left _ _ (by decide : 0 < 2)] at h
  have he (p : Pairing H) :
      (∑ e : Position p k, if respects a b p e then (1:ℝ) else 0) =
        (Fintype.card {e : Position p k // respects a b p e} : ℝ) := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,Fintype.card_subtype]
  simp_rw [he]
  rw [← Nat.cast_sum,h]
  split <;> simp [localFactor]

variable {V : Type} [Fintype V] [DecidableEq V] (H : V → Type) [∀ x, Fintype (H x)] [∀ x, DecidableEq (H x)]

abbrev Stitch := ∀ x, Pairing (H x)

abbrev Marks (P : Stitch H) (k : V → ℕ) := ∀ x, Position (P x) (k x)

def denominator (k : V → ℕ) := ∏ x, localFactor (H x) (k x)

omit [DecidableEq V] [∀ x, DecidableEq (H x)] in
theorem denominator_pos (k : V → ℕ) : 0 < denominator H k :=
  Finset.prod_pos fun _ _ => factor_pos _ _

def legal (k : V → ℕ) (a : ∀ x, H x → Bool) (b : V → Bool) (P : Stitch H)
    (e : Marks H P k) := ∀ x, respects (a x) (b x) (P x) (e x)

private theorem inner_count (k : V → ℕ) (a : ∀ x, H x → Bool) (b : V → Bool)
    (P : Stitch H) :
    (∑ e : Marks H P k, if legal H k a b P e then (1:ℝ) else 0) =
      ∏ x, ∑ i : Position (P x) (k x), if respects (a x) (b x) (P x) i then 1 else 0 := by
  rw [Finset.prod_univ_sum,Fintype.piFinset_univ]
  simp only [Fintype.prod_ite_zero,Finset.prod_const_one,legal]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact ite_cond_congr rfl

theorem product_count (k : V → ℕ) (a : ∀ x, H x → Bool) (b : V → Bool) :
    (∑ P : Stitch H, ∑ e : Marks H P k, if legal H k a b P e then (1:ℝ) else 0) =
      if ∀ x, source (k x) (b x) + (∑ i, sign (a x i)) = 0 then denominator H k else 0 := by
  simp_rw [inner_count]
  have ht := Finset.prod_univ_sum (fun x => Finset.univ (α := Pairing (H x)))
    (fun x p => ∑ i : Position p (k x), if respects (a x) (b x) p i then (1:ℝ) else 0)
  simp_rw [local_count] at ht
  rw [Fintype.prod_ite_zero,Fintype.piFinset_univ] at ht
  exact ht.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair
end

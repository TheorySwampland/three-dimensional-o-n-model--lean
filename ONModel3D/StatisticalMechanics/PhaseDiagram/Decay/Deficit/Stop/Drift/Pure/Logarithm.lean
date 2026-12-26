module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Pure.Series

/-! Through order three the exponent of the exact recentering is a cubic
polynomial in the response. Follow the slot identity for the partition logarithm. See
work/deficit.md, the pure part of the discrete remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair

open Finset Table.Partition Table.Partition.Series Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)

open scoped Classical

section

variable {J : Type} [DecidableEq J] {X : Series J ℝ} {a : J} {B : Finset J}

theorem loga_small (hX : X ∅ = 0) (ha : a ∉ B) (hB : #B < 3) :
    loga X (insert a B) = (X - const (1/2) * X^2 + const (1/3) * X^3 : Series J ℝ) (insert a B) := by
  have hz : (slot a (loga X) * X^3) B = 0 := by
    rw [Series.mul_apply]
    exact sum_eq_zero fun _ _ => by
      rw [pow_short hX ((card_le_card sdiff_subset).trans_lt hB),mul_zero]
  have he : (slot a (loga X) * (1+X) * (1-X+X^2) : Series J ℝ) B =
      (slot a X * (1-X+X^2) : Series J ℝ) B :=
    Series.mul_congr (fun S hS => Low.loga_insert (fun k => ha (hS k)) hX) (fun _ _ => rfl)
  rw [mul_assoc,show (1+X) * (1-X+X^2) = 1 + X^3 by ring,mul_add,mul_one,
    Series.add_apply,hz,add_zero,slot_apply _ ha] at he
  rw [he,mul_add,mul_sub,mul_one,Series.add_apply,Series.sub_apply,
    Series.add_apply,Series.sub_apply,const_mul_apply,const_mul_apply,
    slot_apply _ ha,slot_pow_succ X ha 1,slot_pow_succ X ha 2,pow_one]
  push_cast
  ring

end

variable {I J : Type} [DecidableEq I] [DecidableEq J] {D : Series (I ⊕ J) ℝ}

theorem expo_cut_loga (hD : D ∅ = 0) (θ : ℝ) :
    factor Table.Partition.Pure θ D =
      expo (-(const θ * cut Table.Partition.Pure D) +
        (const (θ^2/2) * cut Table.Partition.Pure (D^2) -
          const (θ^3/3) * cut Table.Partition.Pure (D^3))) := by
  unfold factor
  ext B
  refine expo_congr fun A _ hA => ?_
  have hθ : (const θ * D : Series (I ⊕ J) ℝ) ∅ = 0 := by rw [const_mul_apply,hD,mul_zero]
  rw [Series.neg_apply,Series.add_apply,Series.neg_apply,Series.sub_apply,const_mul_apply,
    const_mul_apply,const_mul_apply]
  by_cases h : Table.Partition.Pure A
  · simp only [cut,h,ite_true]
    obtain ⟨a,ha⟩ := hA
    have h₁ := loga_small hθ (notMem_erase a A)
      (show #(A.erase a) < 3 by
        rw [card_erase_of_mem ha]
        have := h.2
        omega)
    rw [insert_erase ha,Series.add_apply,Series.sub_apply,const_mul_apply,const_mul_apply,
      const_mul_apply,mul_pow,mul_pow,← map_pow,← map_pow,const_mul_apply,const_mul_apply] at h₁
    rw [h₁]
    ring
  · simp [cut,h]

theorem cut_inside (X Y : Series (I ⊕ J) ℝ) :
    cut Table.Partition.Pure (X * Y) =
      cut Table.Partition.Pure (cut Table.Partition.Pure X * cut Table.Partition.Pure Y) := by
  ext B
  by_cases h : Table.Partition.Pure B
  · rw [cut,cut,ite_eq_left h,ite_eq_left h]
    exact Series.mul_congr (fun S hS => (ite_eq_left (pure_hereditary _ _ hS h)).symm)
      (fun S hS => (ite_eq_left (pure_hereditary _ _ hS h)).symm)
  · simp [cut,h]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Weight
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A chain of length n pays for n−1 adjacent pairs. Raising the cost per
item once covers the remaining mark. Only the ordinary leaves give a
discount, hence the passage between the two sheets is bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice

open Network Network.Flow Network.Flow.Grade

variable {a A B b : ℝ}

def leaf : Item → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)

def leaves (w : Family) : ℕ := ∑ i, leaf (w.2 i)

theorem measurable_leaves : Measurable leaves := by
  have hl : Measurable leaf := measurable_const.sumElim measurable_const
  exact measurable_family fun n => Finset.measurable_fun_sum
    (f := fun i (w : Fin n → Item) => leaf (w i)) Finset.univ
    (fun i _ => hl.comp (measurable_pi_apply i))

theorem balance (w : Family) : w.1 + total w = leaves w + count w.2 := by
  have h : w.1 = ∑ _i : Fin w.1, (1:ℕ) := by simp
  unfold total leaves count
  conv => lhs; lhs; rw [h]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases w.2 i with
  | inl _ => rfl
  | inr x => exact (Nat.add_comm 1 x.2.2).trans (Nat.zero_add _).symm

theorem leaves_shrink (B : ℝ) (hb : 0 < b) (w : Family) :
    leaves (shrink B b hb w) = leaves w := by
  refine Finset.sum_congr rfl fun i _ => ?_
  change leaf (Item.scale _ (w.2 i)) = _
  cases w.2 i <;> rfl

def scalar (a : ℝ) (w : Family) := (a⁻¹)^leaves w

theorem identity (ha : 1 ≤ a) (w : Family) :
    a^w.1 * scalar a w = a^count w.2 * (a⁻¹)^total w := by
  have hp := one_pos.trans_le ha
  rw [scalar,inv_pow,inv_pow,← div_eq_mul_inv,← div_eq_mul_inv,
    div_eq_div_iff (pow_pos hp _).ne' (pow_pos hp _).ne',← pow_add,← pow_add,balance,
    add_comm (leaves w)]

theorem bounded (ha : 1 ≤ a) (w : Family) : |scalar a w| ≤ 1 := by
  have h := (inv_pos.mpr (zero_lt_one.trans_le ha)).le
  rw [scalar,abs_of_nonneg (pow_nonneg h _)]
  exact pow_le_one₀ h (inv_le_one_of_one_le₀ ha)

theorem measurable_scalar (a : ℝ) : Measurable (scalar a) :=
  (measurable_from_nat (f := fun n => (a⁻¹)^n)).comp measurable_leaves

def raise (ha : 1 ≤ a) : Sheet A B b →L[ℝ] Sheet A B b :=
  pullback id measurable_id (fun q => scalar a q.2.val)
    ((measurable_scalar a).comp (measurable_subtypeVal.comp measurable_snd)) zero_le_one
    (fun _ => bounded ha _)

theorem out_raise (ha : 1 ≤ a) (T : Sheet A B b) (u : Width) (w : Family) :
    out (raise ha T) (u,w) = scalar a w * out T (u,w) := by
  by_cases h : ∃ y : Index A B b, y.val = w
  · obtain ⟨y,rfl⟩ := h
    rw [out_apply,out_apply]
    rfl
  have hn : ¬∃ v : Width × Index A B b, Prod.map id Subtype.val v = (u,w) := by
    rintro ⟨v,hv⟩
    exact h ⟨v.2,congrArg Prod.snd hv⟩
  rw [out,out,Function.extend_apply' _ _ _ hn,Function.extend_apply' _ _ _ hn]
  exact (mul_zero _).symm

theorem value_raise (ha : 1 ≤ a) (C : ℝ) (hb : 0 < b) (T : Sheet A B b) (u : Width) :
    value (a*C) hb (raise ha T) u = weight a (value C hb (discount ha T) u) := by
  funext w
  rw [value_discount,weight,boost,value,value]
  by_cases h : w.1 = 0
  · have hi : IsEmpty (Fin w.1) := by rw [h]; infer_instance
    rw [ite_eq_left h,ite_eq_left h,total,count,Finset.sum_of_isEmpty,Finset.sum_of_isEmpty,
      pow_zero,pow_zero,one_mul,one_mul]
  rw [ite_eq_right h,ite_eq_right h,out_raise,show scalar a (shrink B b hb w) = scalar a w by
    rw [scalar,leaves_shrink,scalar],load,load,mul_pow]
  linear_combination C^w.1 * markPrice B^(count w.2) * Real.exp (u.val*expense B w.2) *
    out T (u,shrink B b hb w) * identity ha w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice
end

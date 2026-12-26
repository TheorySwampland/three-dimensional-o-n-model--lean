module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Delta
import Mathlib.Tactic

/-! Binomial identities for commuting operators on real functions.
They will be applied to the two diagonal translations of the prism. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open Cyclic (coeff)
open Finset

variable {X : Type*} {A B : Module.End ℝ (X → ℝ)}

theorem binomial (h : Commute A B) (k : ℕ) (f : X → ℝ) (x : X) :
    ((A+B)^k) f x =
      ∑ j : Fin (k+1), (k.choose j.val:ℝ) * ((A^j.val * B^(k-j.val)) f x) := by
  rw [h.add_pow,Finset.sum_range,LinearMap.sum_apply,Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_apply_eq_comp,natCast_apply_eq_smul,map_nsmul,Pi.smul_apply,nsmul_eq_mul]

theorem neg_power (k : ℕ) (f : X → ℝ) (x : X) :
    ((-1 : Module.End ℝ (X → ℝ))^k) f x = (-1:ℝ)^k * f x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,LinearMap.neg_apply,one_apply_eq_self,
      Pi.neg_apply,ih,pow_succ']
    ring

theorem alternating (A : Module.End ℝ (X → ℝ)) (k : ℕ) (f : X → ℝ) (x : X) :
    ((A-1)^k) f x = ∑ j : Fin (k+1), coeff k j * ((A^j.val) f x) := by
  have h := (Commute.one_right A).neg_right
  rw [sub_eq_add_neg,binomial h]
  refine sum_congr rfl fun j _ => ?_
  rw [(h.pow_pow _ _).eq,mul_apply_eq_comp,neg_power,coeff]
  ring

theorem split_power (h : Commute A B) (k : ℕ) (f : X → ℝ) (x : X) :
    ((A*B - 1)^k) f x =
      ∑ j : Fin (k+1), (k.choose j.val : ℝ) *
        ((A^(k-j.val) * ((A-1)^j.val * (B-1)^(k-j.val))) f x) := by
  have ha := (Commute.refl A).sub_left (Commute.one_left _)
  have hb := h.sub_right (Commute.one_right _)
  have hc := ha.mul_right (hb.sub_left (Commute.one_left _))
  rw [show A*B-1 = (A-1)+A*(B-1) by rw [mul_sub,mul_one]; abel,binomial hc]
  refine sum_congr rfl fun j _ => ?_
  rw [hb.mul_pow,← mul_assoc,(ha.pow_pow _ _).eq,mul_assoc]

theorem sum_choose (k : ℕ) :
    (∑ j : Fin (k+1), (k.choose j.val:ℝ)) = 2^k := by
  exact_mod_cast (Fin.sum_univ_eq_sum_range (fun j => k.choose j) (k+1)).trans
    (Nat.sum_range_choose k)

theorem sum_abs_coeff (k : ℕ) : (∑ j : Fin (k+1), |coeff k j|) = 2^k := by
  simp only [coeff,abs_mul,abs_pow,abs_neg,abs_one,one_pow,Nat.abs_cast,one_mul]
  exact sum_choose k

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end

module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Multiset

/-! Read the sum of a test polynomial over the roots, with multiplicity,
from a monic remainder, continuity/cone-heat.md, lines 45–47 and 72–87. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Polynomial

variable {p Φ : ℝ[X]} {d : ℕ}

def rootSum (d : ℕ) (Φ p : ℝ[X]) : ℝ :=
  ((Φ * p.derivative) %ₘ p).coeff (d-1)

private theorem residue_term (hp : p.Monic) (hd : p.natDegree = d)
    {r : ℝ} {q : ℝ[X]} (hm : q.Monic) (hf : p = (X - C r) * q) (Φ : ℝ[X]) :
    ((Φ * q) %ₘ p).coeff (d-1) = Φ.eval r := by
  have hq : q.natDegree + 1 = d := by
    rw [hf, natDegree_mul (X_sub_C_ne_zero _) hm.ne_zero, natDegree_X_sub_C, add_comm] at hd
    exact hd
  have hmod : (Φ * q) %ₘ p = (C (Φ.eval r) * q) %ₘ p := by
    apply modByMonic_eq_of_dvd_sub hp
    rw [← sub_mul, hf]
    exact mul_dvd_mul_right X_sub_C_dvd_sub_C_eval _
  have hlt : (C (Φ.eval r) * q).degree < p.degree := by
    rw [degree_eq_natDegree hp.ne_zero, hd]
    apply degree_le_natDegree.trans_lt
    have hn : q.natDegree < d := by omega
    exact WithBot.coe_lt_coe.mpr ((natDegree_C_mul_le _ q).trans_lt hn)
  rw [hmod, (modByMonic_eq_self_iff hp).mpr hlt, coeff_C_mul,
    show d - 1 = q.natDegree by omega, hm.coeff_natDegree, mul_one]

theorem rootSum_eq (hp : p.Monic) (hs : p.Splits) (hd : p.natDegree = d) (Φ : ℝ[X]) :
    rootSum d Φ p = (p.roots.map fun r => Φ.eval r).sum := by
  classical
  let L : ℝ[X] →+ ℝ := {
    toFun := fun q => ((Φ * q) %ₘ p).coeff (d-1)
    map_zero' := by simp
    map_add' := fun f g => by rw [mul_add, add_modByMonic, coeff_add]
  }
  have hdv : p.derivative =
      (p.roots.map fun r => ((p.roots.erase r).map (X - C ·)).prod).sum := by
    conv_lhs => rw [hs.eq_prod_roots_of_monic hp, derivative_prod]
    simp only [derivative_X_sub_C, mul_one]
  change L p.derivative = _
  rw [hdv, L.map_multiset_sum, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun r hr => ?_)
  refine residue_term hp hd (monic_multisetProd_X_sub_C (p.roots.erase r)) ?_ Φ
  rw [← Multiset.prod_cons, ← Multiset.map_cons (fun x : ℝ => X - C x) r,
    Multiset.cons_erase hr]
  exact hs.eq_prod_roots_of_monic hp

theorem rootSum_nonneg (hp : p.Monic) (hs : p.Splits) (hd : p.natDegree = d)
    (hΦ : ∀ x : ℝ, 0 ≤ Φ.eval x) : 0 ≤ rootSum d Φ p := by
  rw [rootSum_eq hp hs hd]
  exact Multiset.sum_nonneg (Multiset.forall_mem_map_iff.mpr fun x _ => hΦ x)

theorem rootSum_ge_of_mem (hp : p.Monic) (hs : p.Splits) (hd : p.natDegree = d)
    (hΦ : ∀ x : ℝ, 0 ≤ Φ.eval x) {x : ℝ} (hx : x ∈ p.roots) : Φ.eval x ≤ rootSum d Φ p := by
  rw [rootSum_eq hp hs hd]
  exact Multiset.single_le_sum (Multiset.forall_mem_map_iff.mpr fun y _ => hΦ y) _
    (Multiset.mem_map_of_mem _ hx)

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end

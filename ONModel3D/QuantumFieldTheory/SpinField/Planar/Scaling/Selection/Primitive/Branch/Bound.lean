module

public import UniqueCFT.Analysis.Rigidity.Approx.Product
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Coefficient bounds for the branch equations. In a product with a
series vanishing at zero, only lower orders of the other factor enter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Branch

open MvPowerSeries UniqueCFT.Rigidity.Approx

variable {β : Type} {p q : MvPowerSeries β ℂ} {r C A B : ℝ}

private theorem geometric [Fintype β] (s : Finset (β →₀ ℕ)) :
    (∑ d ∈ s, ((1:ℝ)/2)^d.degree) ≤ 2^Fintype.card β := by
  classical
  let e : (β →₀ ℕ) ≃ (β → ℕ) := Finsupp.equivFunOnFinite
  let M := s.sup Finsupp.degree
  let t := Finset.range (M+1)
  let g (_ : β) (j : ℕ) := ((1:ℝ)/2)^j
  have hs : s.image e ⊆ Fintype.piFinset (fun _ : β => t) := by
    rintro _ h
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Finsupp.le_degree i d).trans (Finset.le_sup (f := Finsupp.degree) hd)))
  calc
    _ = ∑ x ∈ s.image e, ∏ i, g i (x i) := by
      rw [Finset.sum_image e.injective.injOn]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finsupp.degree_eq_sum,← Finset.prod_pow_eq_pow_sum]
      rfl
    _ ≤ ∑ x ∈ Fintype.piFinset (fun _ : β => t), ∏ i, g i (x i) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
        Finset.prod_nonneg fun _ _ => pow_nonneg (by norm_num) _
    _ = ∏ i, ∑ j ∈ t, g i j := Finset.sum_prod_piFinset t g
    _ ≤ ∏ _i : β, (2:ℝ) := Finset.prod_le_prod₀
      (fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg (by norm_num) _)
      (fun _ _ => sum_geometric_two_le _)
    _ = _ := by simp

theorem conv_of_estimate [Fintype β] (hr : 0 < r) (hC : 0 ≤ C) (hA : 0 < A)
    (h : ∀ d : β →₀ ℕ, ‖coeff d p‖ * r^d.degree ≤ C * A^d.degree) : Conv p := by
  refine ⟨r / A * (1/2),by positivity,C * 2^Fintype.card β,fun s => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (geometric s) hC)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [mul_pow,← mul_assoc,div_pow,← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (pow_pos hA _)).mpr (h d)) (by positivity)

theorem coeff_product {d : β →₀ ℕ} (hr : 0 ≤ r)
    (hq : Bound q Finsupp.degree r B) (hz : constantCoeff q = 0)
    (hA : 0 ≤ A) (hp : ∀ u : β →₀ ℕ, u.degree < d.degree → ‖coeff u p‖ * r^u.degree ≤ A) :
    ‖coeff d (p*q)‖ * r^d.degree ≤ A * B := by
  classical
  let t := Finset.antidiagonal d
  have hi : Set.InjOn Prod.snd (t : Set ((β →₀ ℕ) × (β →₀ ℕ))) := by
    intro x hx y hy he
    have hm : x.1+x.2 = y.1+y.2 :=
      (Finset.mem_antidiagonal.mp hx).trans (Finset.mem_antidiagonal.mp hy).symm
    exact Prod.ext (add_right_cancel (hm.trans (congrArg _ he.symm))) he
  rw [coeff_mul]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hq (t.image Prod.snd)) hA)
  rw [Finset.sum_image hi,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun x hx => ?_
  have he : x.1+x.2 = d := Finset.mem_antidiagonal.mp hx
  by_cases hx0 : x.2 = 0
  · simp only [hx0,coeff_zero_eq_constantCoeff_apply,hz,mul_zero,norm_zero,zero_mul]
    exact le_rfl
  have hp' : 0 < x.2.degree := Nat.pos_of_ne_zero fun hh => hx0 ((Finsupp.degree_eq_zero_iff _).mp hh)
  have hl : x.1.degree < d.degree := by
    rw [← he,map_add]
    exact Nat.lt_add_of_pos_right hp'
  rw [norm_mul,← he,map_add,pow_add,mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_right (hp _ hl) (mul_nonneg (norm_nonneg _) (pow_nonneg hr _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Branch
end

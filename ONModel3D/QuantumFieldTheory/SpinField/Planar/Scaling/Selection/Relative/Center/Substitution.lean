module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Reverse.System
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Reverse.Leading

/-! The nonlinear part of a change of variables gains one degree
jointly in the flat argument correction and the flat test. A
nonconstant factor is left over when one factor is changed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center

open Reference.Action Reference.Action.Series MvPowerSeries Finsupp
open scoped Classical

variable {ι : Type} {a b : ι → MvPowerSeries ι ℝ} {n : ℕ}

private theorem constant_product (ha : ∀ i, constantCoeff (a i) = 0)
    {u : ι →₀ ℕ} (hu : u ≠ 0) :
    constantCoeff (Reverse.term a u) = 0 := by
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hu
  have hm : single i 1 ≤ u :=
    single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  obtain ⟨v,rfl⟩ := le_iff_exists_add.mp hm
  rw [Reverse.next,map_mul,ha,zero_mul]

private theorem product (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0)
    (h : ∀ i d, Finsupp.degree d < n → coeff d (a i) = coeff d (b i))
    (u d : ι →₀ ℕ) (hd : d.degree ≤ n) (hu : d.degree < n ∨ 2 ≤ u.degree) :
    coeff d (Reverse.term a u) = coeff d (Reverse.term b u) := by
  by_cases h₀ : u = 0
  · simp only [h₀,Reverse.term,Finsupp.prod_zero_index]
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr h₀
  have hm : single i 1 ≤ u :=
    single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  obtain ⟨v,rfl⟩ := le_iff_exists_add.mp hm
  rw [Reverse.next,Reverse.next,coeff_mul,coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have he := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp)
  rw [map_add] at he
  by_cases hz : p.1.degree = 0
  · rw [(Finsupp.degree_eq_zero_iff _).mp hz,coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply,ha,hb,zero_mul,zero_mul]
  by_cases hl : p.1.degree < n
  · rw [h i _ hl,product ha hb h v p.2 (by omega) (Or.inl (by omega))]
  have hv : v ≠ 0 := by
    rintro rfl
    rw [add_zero,degree_single] at hu
    omega
  rw [(Finsupp.degree_eq_zero_iff _).mp (show p.2.degree = 0 by omega),
    coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,
    constant_product ha hv,constant_product hb hv,mul_zero,mul_zero]
termination_by u.degree
decreasing_by subst_vars; rw [map_add,degree_single]; omega

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype ι] {x y : Series ι E}

theorem change_argument (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0)
    (h : ∀ i d, Finsupp.degree d < n → coeff d (a i) = coeff d (b i)) (hx : Flat x) :
    Same (n+1) (change a x) (change b x) := by
  intro d hd
  simp only [change,AddMonoidHom.coe_mk,ZeroHom.coe_mk,term_ofFn]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : u.degree < 2
  · rw [hx u hu,map_zero,smul_zero,smul_zero]
  exact congrArg (fun r : ℝ => r • term u x) (product ha hb h u d
    (Nat.le_of_lt_succ hd) (Or.inr (le_of_not_gt hu)))

theorem change_test (ha : ∀ i, constantCoeff (a i) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (a i)) = 0)
    (h : Same n x y) :
    Same (n+1) (change (step a) x - x) (change (step a) y - y) := by
  intro d hm
  rw [map_sub,map_sub,← sub_eq_zero,sub_sub_sub_comm,← map_sub,← map_sub,← map_sub]
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub,← evaluate_coeff,← evaluate_coeff,evaluate_change (step_zero ha),
    Reverse.leading ha hd _ d,sub_self]
  intro e he
  rw [evaluate_coeff,map_sub,h e (by omega),sub_self,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action.Extension
public import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! Coordinate substitution on test series is semilinear and preserves the initial test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action

open Finset MvPowerSeries

variable {ι E F G : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

namespace Series

variable [Fintype ι] [DecidableEq ι] {a b : ι → MvPowerSeries ι ℝ}

def cutoff (d : ι →₀ ℕ) : Finset (ι →₀ ℕ) :=
  (Finsupp.finite_of_degree_lt (σ := ι) (d.degree+1)).toFinset

omit [DecidableEq ι] in
private theorem scalar_cut (ha : ∀ i, constantCoeff (a i) = 0)
    (p : MvPowerSeries ι ℝ) (d : ι →₀ ℕ) :
    coeff d (subst a p) =
      ∑ n ∈ cutoff d, coeff d (n.prod fun i j => a i ^ j) * coeff n p := by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero ha)]
  suffices h : Function.support (fun n => coeff n p •
      coeff d (n.prod fun i j => a i ^ j)) ⊆ (cutoff d : Set (ι →₀ ℕ)) by
    rw [finsum_eq_sum_of_support_subset _ h]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  intro n hn
  have h : coeff d (n.prod fun i j => a i ^ j) ≠ 0 := right_ne_zero_of_smul hn
  simp only [cutoff,mem_coe,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
  by_contra! he
  apply h
  rw [Finsupp.prod]
  refine coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_of_succ_le he))
    (.trans ?_ (le_order_prod _ n.support)))
  exact mod_cast sum_le_sum fun i _ => le_order_pow_of_constantCoeff_eq_zero _ (ha i)

/-- Pull back an arbitrary series of tests by a centered formal motion. -/
def change (a : ι → MvPowerSeries ι ℝ) : Series ι E →+ Series ι E where
  toFun x := ofFn fun d => ∑ n ∈ cutoff d,
    coeff d (n.prod fun i j => a i ^ j) • term n x
  map_zero' := by apply ext; intro d; simp
  map_add' x y := by apply ext; intro d; simp [smul_add,sum_add_distrib]

omit [DecidableEq ι] in
theorem evaluate_change (ha : ∀ i, constantCoeff (a i) = 0)
    (L : E →ₗ[ℝ] ℝ) (x : Series ι E) :
    evaluate L (change a x) = subst a (evaluate L x) := by
  apply MvPowerSeries.ext
  intro d
  rw [scalar_cut ha]
  simp only [evaluate_coeff,change,AddMonoidHom.coe_mk,ZeroHom.coe_mk,term_ofFn,map_sum,
    map_smul,smul_eq_mul]

theorem change_smul (ha : ∀ i, constantCoeff (a i) = 0)
    (p : MvPowerSeries ι ℝ) (x : Series ι E) :
    change a (p • x) = subst a p • change a x := by
  apply detected
  intro L
  rw [evaluate_change ha,evaluate_smul,evaluate_smul,evaluate_change ha,
    subst_mul (hasSubst_of_constantCoeff_zero ha)]

theorem change_embed (ha : ∀ i, constantCoeff (a i) = 0) (x : E) :
    change a (embed x) = embed x := by
  apply detected
  intro L
  rw [evaluate_change ha,evaluate_embed,subst_C]

omit [DecidableEq ι] in
theorem change_initial (ha : ∀ i, constantCoeff (a i) = 0) (x : Series ι E) :
    term 0 (change a x) = term 0 x := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  classical
  have h₀ : cutoff (0 : ι →₀ ℕ) = {0} := by
    ext d
    simp [cutoff,Finsupp.degree_eq_zero_iff]
  rw [map_sub,← evaluate_coeff,evaluate_change ha,← evaluate_coeff,sub_eq_zero,
    scalar_cut ha,h₀,sum_singleton]
  simp

end Series

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Graph

/-! Centered substitution from a multivariate stationary series to a
different number of directions. Only finitely many input degrees enter each output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis


open Filter Finset Module Reference Reference.Action Reference.Action.Series MvPowerSeries
open scoped Classical Topology

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {a : ι → MvPowerSeries κ ℝ}


def terms (ι : Type) [Fintype ι] (n : ℕ) : Finset (ι →₀ ℕ) :=
  (Finsupp.finite_of_degree_lt (σ := ι) (n+1)).toFinset

omit [DecidableEq ι] in
theorem mem_terms {n : ℕ} {d : ι →₀ ℕ} :
    d ∈ terms ι n ↔ d.degree ≤ n := by
  simp [terms]

def pull (a : ι → MvPowerSeries κ ℝ) : Series ι E →+ Series κ E where
  toFun x := ofFn fun d => ∑ n ∈ terms ι d.degree,
    coeff d (n.prod fun i j => a i ^ j) • term n x
  map_zero' := by apply Series.ext; intro d; simp
  map_add' x y := by apply Series.ext; intro d; simp [smul_add,sum_add_distrib]

omit [DecidableEq ι] [DecidableEq κ] in
theorem term_pull (a : ι → MvPowerSeries κ ℝ) (x : Series ι E) (d : κ →₀ ℕ) :
    term d (pull a x) = ∑ n ∈ terms ι d.degree,
      coeff d (n.prod fun i j => a i ^ j) • term n x := rfl


omit [DecidableEq ι] [DecidableEq κ] in
theorem reduced_coeff (ha : ∀ i, constantCoeff (a i) = 0)
    (p : MvPowerSeries ι ℝ) (d : κ →₀ ℕ) :
    coeff d (subst a p) =
      ∑ n ∈ terms ι d.degree, coeff d (n.prod fun i j => a i ^ j) * coeff n p := by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero ha)]
  suffices h : Function.support (fun n => coeff n p •
      coeff d (n.prod fun i j => a i ^ j)) ⊆ (terms ι d.degree : Set (ι →₀ ℕ)) by
    rw [finsum_eq_sum_of_support_subset _ h]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  intro n hn
  have h : coeff d (n.prod fun i j => a i ^ j) ≠ 0 := right_ne_zero_of_smul hn
  rw [mem_coe,mem_terms]
  by_contra! he
  apply h
  rw [Finsupp.prod]
  refine coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr he) (.trans ?_ (le_order_prod _ n.support)))
  exact mod_cast sum_le_sum fun i _ => le_order_pow_of_constantCoeff_eq_zero _ (ha i)

omit [DecidableEq ι] [DecidableEq κ] in
theorem evaluate_pull (ha : ∀ i, constantCoeff (a i) = 0)
    (L : E →ₗ[ℝ] ℝ) (x : Series ι E) :
    evaluate L (pull a x) = subst a (evaluate L x) := by
  apply MvPowerSeries.ext
  intro d
  rw [reduced_coeff ha]
  simp only [evaluate_coeff,term_pull,map_sum,map_smul,smul_eq_mul]

theorem pull_linear (a : ι → MvPowerSeries κ ℝ) (L : E →ₗ[ℝ] F) (x : Series ι E) :
    pull a (linear L x) = linear L (pull a x) := by
  apply Series.ext
  intro d
  simp only [term_linear,term_pull,map_sum,map_smul]

theorem pull_smul (ha : ∀ i, constantCoeff (a i) = 0)
    (p : MvPowerSeries ι ℝ) (x : Series ι E) :
    pull a (p • x) = subst a p • pull a x := by
  apply detected
  intro L
  rw [evaluate_pull ha,evaluate_smul,evaluate_smul,evaluate_pull ha,
    subst_mul (hasSubst_of_constantCoeff_zero ha)]

theorem pull_embed (ha : ∀ i, constantCoeff (a i) = 0) (x : E) :
    pull a (embed x) = embed x := by
  apply detected
  intro L
  rw [evaluate_pull ha,Series.evaluate_embed,subst_C,Series.evaluate_embed]

omit [DecidableEq ι] [DecidableEq κ] in
theorem pull_initial (a : ι → MvPowerSeries κ ℝ) (x : Series ι E) :
    term 0 (pull a x) = term 0 x := by
  have h₀ : terms ι 0 = {0} := by
    ext d
    simp [mem_terms,Finsupp.degree_eq_zero_iff]
  rw [term_pull,map_zero,h₀,sum_singleton]
  simp

omit [DecidableEq ι] [DecidableEq κ] in
theorem pull_same (a : ι → MvPowerSeries κ ℝ)
    {n : ℕ} {x y : Series ι E} (h : Letter.Center.Same n x y) :
    Letter.Center.Same n (pull a x) (pull a y) := by
  intro d hd
  rw [term_pull,term_pull]
  exact sum_congr rfl fun j hj => by rw [h j ((mem_terms.mp hj).trans_lt hd)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action.Backward

/-! Verify semilinear operations on constant tests alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action

open Finset MvPowerSeries

variable {ι E F G : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

namespace Series

variable [Fintype ι] [DecidableEq ι] {a b : ι → MvPowerSeries ι ℝ}

/-- Two semilinear operations with the same centered substitution are
equal when they agree on ordinary tests. The first active coordinate of
the scalar product always lowers the order on the remaining test. -/
theorem twisted_ext {T U : Series ι E →+ Series ι F}
    (hb : ∀ i, constantCoeff (b i) = 0)
    (ht : ∀ i x, T ((X i : MvPowerSeries ι ℝ) • x) = b i • T x)
    (hu : ∀ i x, U ((X i : MvPowerSeries ι ℝ) • x) = b i • U x)
    (he : ∀ e, T (embed e) = U (embed e)) (x : Series ι E) : T x = U x := by
  apply ext
  intro d
  generalize hd : d.degree = k
  induction k using Nat.strong_induction_on generalizing x d with
  | ind k ih =>
    obtain ⟨u,h⟩ := remainder x
    have ht' := congrArg T h
    have hu' := congrArg U h
    rw [map_sub,sub_eq_iff_eq_add,map_sum,he] at ht'
    rw [map_sub,sub_eq_iff_eq_add,map_sum] at hu'
    rw [ht',hu',map_add,map_add,map_sum,map_sum]
    refine congrArg (· + _) (sum_congr rfl fun i _ => ?_)
    rw [ht,hu,term_smul,term_smul]
    refine sum_congr rfl fun a ha => ?_
    by_cases h₀ : a.1 = 0
    · rw [h₀,coeff_zero_eq_constantCoeff_apply,hb,zero_smul,zero_smul]
    have hm := congrArg Finsupp.degree (mem_antidiagonal.mp ha)
    rw [map_add,hd] at hm
    have hh := (Finsupp.degree_eq_zero_iff _).not.mpr h₀
    rw [ih a.2.degree (by omega) (u i) a.2 rfl]

theorem backward_X (hb : ∀ i, constantCoeff (b i) = 0)
    (A : (ι →₀ ℕ) → E →ₗ[ℝ] E) (i : ι) (x : Series ι E) :
    backward b A ((X i : MvPowerSeries ι ℝ) • x) = b i • backward b A x := by
  change change b (lift A (_ • x)) = b i • change b (lift A x)
  rw [map_smul,change_smul hb,subst_X (hasSubst_of_constantCoeff_zero hb)]

end Series

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action
end

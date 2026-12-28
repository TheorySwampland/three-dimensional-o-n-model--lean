module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action.Lift

/-! A formal linear reading is completely determined by ordinary constant tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action

open Finset MvPowerSeries

variable {ι E F G : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

namespace Series

variable [DecidableEq ι]

def read (L : E →ₗ[ℝ] ℝ) : Series ι E →ₗ[MvPowerSeries ι ℝ] MvPowerSeries ι ℝ where
  toFun := evaluate L
  map_add' := map_add (evaluate L)
  map_smul' := evaluate_smul L

theorem read_coeff (L : E →ₗ[ℝ] ℝ) (x : Series ι E) (d : ι →₀ ℕ) :
    coeff d (read L x) = L (term d x) := rfl

def value (A : (ι →₀ ℕ) → E →ₗ[ℝ] ℝ) :
    Series ι E →ₗ[MvPowerSeries ι ℝ] MvPowerSeries ι ℝ :=
  (read LinearMap.id).comp (lift A)

theorem value_coeff (A : (ι →₀ ℕ) → E →ₗ[ℝ] ℝ) (x : Series ι E) (d : ι →₀ ℕ) :
    coeff d (value A x) = ∑ a ∈ antidiagonal d, A a.1 (term a.2 x) := rfl

theorem value_embed (A : (ι →₀ ℕ) → E →ₗ[ℝ] ℝ) (x : E) (d : ι →₀ ℕ) :
    coeff d (value A (embed x)) = A d x := lift_embed A x d

variable [Fintype ι]

theorem vanish (T : Series ι E →ₗ[MvPowerSeries ι ℝ] MvPowerSeries ι ℝ)
    (ht : ∀ x, T (embed x) = 0) (x : Series ι E) : T x = 0 := by
  apply MvPowerSeries.ext
  intro d
  rw [coeff_zero]
  generalize hd : d.degree = k
  induction k using Nat.strong_induction_on generalizing x d with
  | ind k ih =>
    obtain ⟨u,hu⟩ := remainder x
    have he := congrArg T hu
    rw [map_sub,ht,sub_zero,map_sum] at he
    rw [he,map_sum]
    refine sum_eq_zero fun i _ => ?_
    rw [map_smul,smul_eq_mul,coeff_mul]
    refine sum_eq_zero fun a ha => ?_
    by_cases h : a.1 = 0
    · rw [h,coeff_zero_X,zero_mul]
    have hm := congrArg Finsupp.degree (mem_antidiagonal.mp ha)
    rw [map_add,hd] at hm
    have hh := (Finsupp.degree_eq_zero_iff _).not.mpr h
    rw [ih a.2.degree (by omega) (u i) a.2 rfl,mul_zero]

theorem scalar_ext {T U : Series ι E →ₗ[MvPowerSeries ι ℝ] MvPowerSeries ι ℝ}
    (h : ∀ x, T (embed x) = U (embed x)) : T = U := by
  apply LinearMap.ext
  intro x
  exact sub_eq_zero.mp (vanish (T-U) (fun e => sub_eq_zero.mpr (h e)) x)

theorem lift_ext {T U : Series ι E →ₗ[MvPowerSeries ι ℝ] Series ι F}
    (h : ∀ x, T (embed x) = U (embed x)) : T = U := by
  apply LinearMap.ext
  intro x
  apply detected
  intro L
  have he : (read L).comp T = (read L).comp U :=
    scalar_ext fun e => congrArg (read L) (h e)
  exact DFunLike.congr_fun he x

end Series

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action
end

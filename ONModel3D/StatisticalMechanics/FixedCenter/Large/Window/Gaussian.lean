module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Wave
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp

/-! Gaussian averages of finite waves. The average represents the smoothing,
and pairing it with a linear form represents one derivative,
uniform-phase-diagram/center/smooth.md, (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window

open MeasureTheory ProbabilityTheory Complex

theorem integral_cexp_normal (z : ℂ) :
    ∫ x : ℝ, cexp (z * x) ∂gaussianReal 0 1 = cexp (z^2 / 2) := by
  have h := complexMGF_id_gaussianReal (μ := 0) (v := 1) z
  simpa [complexMGF] using h

theorem integral_mul_cexp_normal (z : ℂ) :
    ∫ x : ℝ, (x : ℂ) * cexp (z * x) ∂gaussianReal 0 1 = z * cexp (z^2 / 2) := by
  have hz : z.re ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
    rw [integrableExpSet_id_gaussianReal, interior_univ]
    exact Set.mem_univ _
  have h := hasDerivAt_integral_pow_mul_exp hz 0
  simp only [pow_zero, one_mul, zero_add, pow_one, id_eq, integral_cexp_normal] at h
  have h' : HasDerivAt (fun z : ℂ => cexp (z^2 / 2)) (z * cexp (z^2 / 2)) z := by
    have h0 : HasDerivAt (fun z : ℂ => z^2 / 2) z z := by
      refine ((hasDerivAt_pow 2 z).div_const 2).congr_deriv ?_
      push_cast
      ring
    exact h0.cexp.congr_deriv (mul_comm _ _)
  exact h.unique h'

theorem integral_normal : ∫ x : ℝ, x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal

theorem integral_sq_normal : ∫ x : ℝ, x^2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero (X := fun x : ℝ => x) measurable_id.aemeasurable
    integral_normal] at h
  simpa using h

variable {κ : Type*} [Fintype κ]

/-- Independent standard normal variables. -/
def noise (κ : Type*) [Fintype κ] : Measure (κ → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (noise κ) := by
  unfold noise
  infer_instance

theorem integrable_coord (k : κ) : Integrable (fun z : κ → ℝ => z k) (noise κ) := by
  have h : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  exact (measurePreserving_eval (fun _ : κ => gaussianReal 0 1) k).integrable_comp_of_integrable h

theorem integrable_linear (d : κ → ℝ) : Integrable (fun z : κ → ℝ => ∑ k, d k * z k) (noise κ) :=
  integrable_finsetSum _ fun k _ => (integrable_coord k).const_mul (d k)

theorem integral_linear_sq (d : κ → ℝ) :
    Integrable (fun z : κ → ℝ => (∑ k, d k * z k)^2) (noise κ) ∧
      ∫ z, (∑ k, d k * z k)^2 ∂noise κ = ∑ k, d k ^ 2 := by
  classical
  have hL (k : κ) : MemLp (fun z : κ → ℝ => z k) 2 (noise κ) :=
    (memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : κ => gaussianReal 0 1) k)
  have hi (k l : κ) : Integrable (fun z : κ → ℝ => z k * z l) (noise κ) :=
    (hL k).integrable_mul (hL l)
  have hv (k l : κ) : ∫ z : κ → ℝ, z k * z l ∂noise κ = if k = l then 1 else 0 := by
    let f (i : κ) (x : ℝ) : ℝ := (if i = k then x else 1) * (if i = l then x else 1)
    have he (z : κ → ℝ) : ∏ i, f i (z i) = z k * z l := by
      simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    simp only [← he]
    rw [noise, integral_fintype_prod_eq_prod]
    by_cases h : k = l
    · subst l
      rw [ite_eq_left rfl]
      refine Finset.prod_eq_one fun i _ => ?_
      by_cases hk : i = k
      · simp only [f, hk, ite_true, ← sq, integral_sq_normal]
      · simp [f, hk]
    · rw [ite_eq_right h]
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      simp only [f, ite_true, h, ite_false, mul_one, integral_normal]
  have he : (fun z : κ → ℝ => (∑ k, d k * z k)^2) =
      fun z => ∑ k, ∑ l, d k * d l * (z k * z l) := by
    funext z
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  refine ⟨integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    (hi k l).const_mul _, ?_⟩
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (hi k l).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => (hi k l).const_mul _]
  simp only [integral_const_mul, hv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, sq]

theorem integral_phase (a : κ → ℝ) :
    ∫ z : κ → ℝ, cexp ((∑ k, a k * z k : ℝ) * I) ∂noise κ =
      cexp ((-(∑ k, a k ^ 2) / 2 : ℝ)) := by
  have he (z : κ → ℝ) : cexp ((∑ k, a k * z k : ℝ) * I) = ∏ k, cexp ((a k * I) * z k) := by
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [he]
  rw [noise, integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun k (x : ℝ) => cexp ((a k * I) * x))]
  simp only [integral_cexp_normal]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, I_sq]
  ring

theorem integral_coord_phase (a : κ → ℝ) (l : κ) :
    ∫ z : κ → ℝ, (z l : ℂ) * cexp ((∑ k, a k * z k : ℝ) * I) ∂noise κ =
      a l * I * cexp ((-(∑ k, a k ^ 2) / 2 : ℝ)) := by
  classical
  let f (k : κ) (x : ℝ) : ℂ := (if k = l then (x : ℂ) else 1) * cexp ((a k * I) * x)
  have he (z : κ → ℝ) : (z l : ℂ) * cexp ((∑ k, a k * z k : ℝ) * I) = ∏ k, f k (z k) := by
    simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    rw [← Complex.exp_sum]
    congr 2
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hf (k : κ) : ∫ x : ℝ, f k x ∂gaussianReal 0 1 =
      (if k = l then (a l * I : ℂ) else 1) * cexp ((a k * I)^2 / 2) := by
    by_cases h : k = l
    · subst l
      simp only [f, ite_true, integral_mul_cexp_normal]
    · simp only [f, h, ite_false, one_mul, integral_cexp_normal]
  simp only [he]
  rw [noise, integral_fintype_prod_eq_prod (𝕜 := ℂ) f]
  simp only [hf, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  rw [← Complex.exp_sum]
  congr 2
  push_cast
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, I_sq]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window
end

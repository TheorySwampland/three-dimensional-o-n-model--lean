module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.MeasureTheory.Integral.PeakFunction
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic

/-! Convolution with a power of a quadratic polynomial takes a function of compact
support to a polynomial, and the derivatives fall on the function. This is the
uniform approximation with derivatives used in
uniform-phase-diagram/center/sign.md, line 95. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign

open Filter MeasureTheory MvPolynomial Metric
open scoped Convolution Topology

variable {κ : Type*} [Fintype κ]

/-- The value of a polynomial at a vector. -/
def value (p : MvPolynomial κ ℝ) (x : EuclideanSpace ℝ κ) : ℝ := eval (fun k => x k) p

omit [Fintype κ] in
theorem continuous_value (p : MvPolynomial κ ℝ) : Continuous (value p) :=
  (MvPolynomial.continuous_eval p).comp
    (continuous_pi fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous)

/-- Convolution of two real functions. -/
def blend (φ g : EuclideanSpace ℝ κ → ℝ) (x : EuclideanSpace ℝ κ) : ℝ :=
  (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x

variable {φ g : EuclideanSpace ℝ κ → ℝ}

theorem blend_eq (φ g : EuclideanSpace ℝ κ → ℝ) (x : EuclideanSpace ℝ κ) :
    blend φ g x = ∫ t, φ t * g (x - t) := rfl

theorem blend_swap (φ g : EuclideanSpace ℝ κ → ℝ) (x : EuclideanSpace ℝ κ) :
    blend φ g x = ∫ t, φ (x - t) * g t := convolution_mul_swap

/-- Convolution with a polynomial is a polynomial. -/
theorem exists_blend (p : MvPolynomial κ ℝ) : ∀ g : EuclideanSpace ℝ κ → ℝ, Continuous g →
    HasCompactSupport g → ∃ P : MvPolynomial κ ℝ, ∀ x, value P x = blend (value p) g x := by
  have hi (q : MvPolynomial κ ℝ) (g : EuclideanSpace ℝ κ → ℝ) (hg : Continuous g)
      (hc : HasCompactSupport g) (x : EuclideanSpace ℝ κ) :
      Integrable fun t => value q (x - t) * g t :=
    (((continuous_value q).comp (continuous_const.sub continuous_id)).mul hg)
      |>.integrable_of_hasCompactSupport (hc.mul_left (f := fun t => value q (x - t)))
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro g _ _
    refine ⟨C (c * ∫ t, g t), fun x => ?_⟩
    simp only [blend_swap, value, eval_C, integral_const_mul]
  | add p q hp hq =>
    intro g hg hc
    obtain ⟨P, hP⟩ := hp g hg hc
    obtain ⟨Q, hQ⟩ := hq g hg hc
    refine ⟨P + Q, fun x => ?_⟩
    have h1 : value (P + Q) x = value P x + value Q x := map_add _ _ _
    rw [h1, hP, hQ, blend_swap, blend_swap, blend_swap, ← integral_add (hi p g hg hc x)
      (hi q g hg hc x)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have h2 : value (p + q) (x - t) = value p (x - t) + value q (x - t) := map_add _ _ _
    simp only [h2, add_mul]
  | mul_X p k hp =>
    intro g hg hc
    have hx : Continuous fun t : EuclideanSpace ℝ κ => t k :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    have hc' : HasCompactSupport fun t : EuclideanSpace ℝ κ => t k * g t := hc.mul_left
    obtain ⟨P, hP⟩ := hp g hg hc
    obtain ⟨Q, hQ⟩ := hp (fun t => t k * g t) (hx.mul hg) hc'
    refine ⟨X k * P - Q, fun x => ?_⟩
    have h1 : value (X k * P - Q) x = x k * value P x - value Q x := by simp [value]
    have i1 : Integrable fun t => x k * (value p (x - t) * g t) := (hi p g hg hc x).const_mul _
    have i2 : Integrable fun t => value p (x - t) * (t k * g t) :=
      hi p (fun t => t k * g t) (hx.mul hg) hc' x
    rw [h1, hP, hQ, blend_swap, blend_swap, blend_swap, ← integral_const_mul, ← integral_sub i1 i2]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have h2 : value (p * X k) (x - t) = value p (x - t) * (x k - t k) := by simp [value]
    simp only [h2]
    ring

/-- The derivative of a convolution falls on the smooth factor. -/
theorem hasFDerivAt_blend (hφ : Continuous φ) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (x : EuclideanSpace ℝ κ) : ∃ D : EuclideanSpace ℝ κ →L[ℝ] ℝ,
      HasFDerivAt (blend φ g) D x ∧ ∀ e, D e = blend φ (fun y => fderiv ℝ g y e) x := by
  refine ⟨_, hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (hφ.locallyIntegrable (μ := volume)) hg x, fun e => ?_⟩
  exact convolution_precompR_apply _ hφ.locallyIntegrable (hc.fderiv ℝ)
    (hg.continuous_fderiv one_ne_zero) x e

omit [Fintype κ] in
theorem hasDerivAt_value (P : MvPolynomial κ ℝ) (x : EuclideanSpace ℝ κ) [DecidableEq κ] (k : κ) :
    HasDerivAt (fun s : ℝ => value P (x + s • EuclideanSpace.single k 1))
      (value (pderiv k P) x) 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa [value] using hasDerivAt_const (0:ℝ) c
  | add p q hp hq => simpa [value] using hp.fun_add hq
  | mul_X p l hp =>
    have hx : HasDerivAt (fun s : ℝ => x l + s * (EuclideanSpace.single k (1:ℝ) l))
        (EuclideanSpace.single k (1:ℝ) l) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (EuclideanSpace.single k (1:ℝ) l)).const_add (x l)
    have h := hp.fun_mul hx
    have e : (fun s : ℝ => value (p * X l) (x + s • EuclideanSpace.single k 1)) =
        fun s : ℝ => value p (x + s • EuclideanSpace.single k 1) *
          (x l + s * (EuclideanSpace.single k (1:ℝ) l)) := by
      funext s
      simp [value]
    rw [e]
    refine h.congr_deriv ?_
    simp only [zero_smul, add_zero, zero_mul, value, Derivation.leibniz, pderiv_X, smul_eq_mul,
      map_add, map_mul, eval_X]
    by_cases hl : l = k
    · subst hl
      simp
      ring
    · simp [hl]
      ring

/-- The partial derivatives of a polynomial convolution. -/
theorem value_pderiv [DecidableEq κ] {P : MvPolynomial κ ℝ} (hφ : Continuous φ)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (h : ∀ x, value P x = blend φ g x) (k : κ)
    (x : EuclideanSpace ℝ κ) : value (pderiv k P) x =
      blend φ (fun y => fderiv ℝ g y (EuclideanSpace.single k 1)) x := by
  obtain ⟨D, hD, he⟩ := hasFDerivAt_blend hφ hg hc x
  rw [← he]
  have h1 := hasDerivAt_value P x k
  have h2 : HasDerivAt (fun s : ℝ => x + s • EuclideanSpace.single k (1:ℝ))
      (EuclideanSpace.single k 1) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (EuclideanSpace.single k (1:ℝ))).const_add x
  have h3 : HasFDerivAt (value P) D (x + (0:ℝ) • EuclideanSpace.single k (1:ℝ)) := by
    rw [zero_smul, add_zero]
    exact hD.congr_of_eventuallyEq (Eventually.of_forall h)
  have h4 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => x + s • EuclideanSpace.single k (1:ℝ))
    (0:ℝ) h3 h2
  exact h1.unique h4

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign
end

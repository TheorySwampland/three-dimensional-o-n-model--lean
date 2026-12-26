module

public import ONModel3D.StatisticalMechanics.Cylinder.Extension.Kernel

/-! Bound complex transfers pointwise in the norm weighted by a positive vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Extension

open MeasureTheory Filter
open PhaseDiagram
open FixedCenter.Large
open Charge (Turn motion)
open scoped InnerProductSpace ComplexConjugate Topology

variable {N L d : ℕ+} {β b r M B E : ℝ} {i j : Fin N}

variable {f g : Wave N L} {A : ℝ} {z : ℂ}

structure Weight (β b : ℝ) (f : Wave N L) : Prop where
  value : 0 < b
  pos : ∀ s, 0 < (f s).re
  fixed : ∀ g s t, Rotates g s t → f t = f s
  eigen : IsEigenfunction β b f

def Below (f : Wave N L) (A : ℝ) (g : Wave N L) :=
  ∀ s, ‖g s‖ ≤ A * (f s).re

theorem Weight.imaginary (hf : Weight β b f) (h : i ≠ j) (u : ℝ) :
    motion β (turn h) (potential N L β) (u * Complex.I) f = (b : ℂ) • f := by
  have ht : Charge.turned ((turn h).rotation (-u)) f = f :=
    ContinuousMap.ext fun s => hf.fixed _ _ _ (rotates h (-u) s)
  rw [Charge.motion_mul_I (invariant N L β), ht, motion_eigen _ hf.eigen]

theorem Weight.step (hf : Weight β b f) (hβ : 0 ≤ β) (h : i ≠ j) (hz : ‖z‖ ≤ 1)
    (hg : Below f A g) :
    Below f (Real.exp (2 * β * (L.val : ℝ)^2 * ‖z‖^2) * b * A)
      (motion β (turn h) (potential N L β) z g) := by
  intro s
  let H : Layer N L → ℂ := fun t => twisted L β (turn h) (z.im * Complex.I) (s,t) * f t
  let C := Real.exp (2 * β * (L.val : ℝ)^2 * ‖z‖^2)
  have hH : Continuous H := ((twisted L β (turn h) (z.im * Complex.I)).continuous.comp
    (continuous_const.prodMk continuous_id)).mul f.continuous
  have he : ∫ t, H t ∂Vacuum.law N L = (b : ℂ) * f s := by
    rw [← show (motion β (turn h) (potential N L β) (z.im * Complex.I) f) s =
      ∫ t, H t ∂Vacuum.law N L from rfl, hf.imaginary]
    rfl
  have hb : ∫ t, C * A * (H t).re ∂Vacuum.law N L = C * b * A * (f s).re := by
    have hi : (∫ t, (H t).re ∂Vacuum.law N L) = (∫ t, H t ∂Vacuum.law N L).re :=
      integral_re (Charge.integrable_of_continuous _ hH)
    rw [integral_const_mul, hi, he,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [motion_apply, ← hb]
  refine norm_integral_le_of_norm_le
    (Charge.integrable_of_continuous _ (continuous_const.mul (Complex.continuous_re.comp hH)))
    (ae_of_all _ fun t => ?_)
  dsimp only [H]
  rw [norm_mul, twisted_imaginary, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  refine (mul_le_mul (norm_le hβ (turn h) hz s t) (hg t) (norm_nonneg _)
    (mul_nonneg (Real.exp_pos _).le (Vacuum.kernel_pos _ _ _).le)).trans_eq ?_
  dsimp only [C]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Extension
end

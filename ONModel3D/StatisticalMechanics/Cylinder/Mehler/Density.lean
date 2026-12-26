module

public import ONModel3D.StatisticalMechanics.Cylinder.Mehler.Definition
import Mathlib.Tactic

/-! Changing between the stationary Gaussian and Lebesgue reference measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler

open Finset Filter MeasureTheory ProbabilityTheory FixedCenter
open scoped Topology Matrix NNReal Real

variable {I : Type} [Fintype I] {u v t : ℝ}

theorem pdf_density (ht : 0 < t) (x : I → ℝ) :
    Four.Elliptic.Density (Four.Noise.gaussian x t.toNNReal) (pdf t x) := by
  have h := Four.Noise.gaussian_density x (Real.sqrt_pos.mpr ht)
  have he : Five.Heat.pdf (√t) x = pdf t x := by
    funext y
    rw [Five.Heat.pdf, Real.sq_sqrt ht.le]
    rfl
  rwa [he, Real.sq_sqrt ht.le] at h

theorem pdf_pos (ht : 0 < t) (x y : I → ℝ) : 0 < pdf t x y :=
  (pdf_density ht x).pos y

theorem pdf_integral (ht : 0 < t) (x : I → ℝ) : (∫ y, pdf t x y) = 1 := by
  simpa only [mul_one, integral_const, probReal_univ, one_smul] using
    ((pdf_density ht x).integral (fun _ => 1)).symm

theorem stationary (I : Type) [Fintype I] :
    Four.Elliptic.Density (ν I) (pdf 1 0) := by
  have h := pdf_density one_pos (0 : I → ℝ)
  rw [Real.toNNReal_one] at h
  exact h

theorem continuous_pdf (t : ℝ) : Continuous fun p : (I → ℝ) × (I → ℝ) => pdf t p.1 p.2 := by
  unfold pdf gaussianPDFReal
  fun_prop

theorem continuous_D (u : ℝ) : Continuous fun p : (I → ℝ) × (I → ℝ) => D u p.1 p.2 := by
  unfold D
  apply Continuous.div
  · unfold pdf gaussianPDFReal
    fun_prop
  · unfold pdf gaussianPDFReal
    fun_prop
  · exact fun p => (pdf_pos one_pos 0 p.2).ne'

theorem continuous_U (u : ℝ) : Continuous fun p : (I → ℝ) × (I → ℝ) => U u p.1 p.2 :=
  (continuous_D _).div_const _

theorem continuous_joint (u v : ℝ) :
    Continuous (joint (I := I) u v) :=
  ((continuous_D _).mul (continuous_D _)).div_const _

theorem D_pos (hu : u ∈ Set.Ioo (0 : ℝ) 1) (x y : I → ℝ) : 0 < D u x y :=
  div_pos (pdf_pos (var_pos hu) _ _) (pdf_pos one_pos _ _)

theorem U_pos (hu : u ∈ Set.Ioo (0 : ℝ) 1) (x y : I → ℝ) : 0 < U u x y :=
  div_pos (D_pos hu _ _) (Real.sqrt_pos.mpr (trace_pos _ (sq_mem hu)))

theorem joint_pos (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (p : (I → ℝ) × (I → ℝ)) : 0 < joint u v p :=
  div_pos (mul_pos (D_pos hu _ _) (D_pos hv _ _)) (trace_pos _ (mul_mem hu hv))

theorem pdf_mul_D (u : ℝ) (x y : I → ℝ) :
    pdf 1 0 y * D u x y = pdf (1 - u ^ 2) (u • x) y := by
  rw [D, mul_div_cancel₀ _ (pdf_pos one_pos _ _).ne']

theorem integral_D (hu : u ∈ Set.Ioo (0 : ℝ) 1) (x : I → ℝ) :
    (∫ y, D u x y ∂ν I) = 1 := by
  rw [(stationary I).integral]
  simp only [pdf_mul_D, pdf_integral (var_pos hu)]

theorem D_law (hu : u ∈ Set.Ioo (0 : ℝ) 1) (x : I → ℝ) (f : (I → ℝ) → ℝ) :
    (∫ y, D u x y * f y ∂ν I) =
      ∫ y, f y ∂Four.Noise.gaussian (u • x) (1 - u ^ 2).toNNReal := by
  rw [(stationary I).integral, (pdf_density (var_pos hu) (u • x)).integral]
  simp only [← mul_assoc, pdf_mul_D]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler
end

module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Push.Direction

/-! Of the two directions of the lifted radius, choose one whose mixed term is nonnegative. This works also when the original radius is zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Push

open Finset MeasureTheory Real
open Four.Stream (Graph)
open Moderate.Coupling (Distinct)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open PhaseDiagram
open LeeYang (prior)
open scoped ENNReal NNReal ComplexConjugate Topology

theorem norm_sq_affine (x : ℝ) (z w : ℂ) :
    ‖(x : ℂ) * z + w‖ ^ 2 =
      x ^ 2 * ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * x * (z.re * w.re + z.im * w.im) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem radial_choice {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (z w : ℂ) :
    ∃ neg, ‖(x : ℂ) * z + w‖ ≤ ‖signed neg ((y : ℂ) * z) + w‖ := by
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxy 2) (sq_nonneg ‖z‖)
  rcases le_total 0 (z.re * w.re + z.im * w.im) with hp | hp
  · refine ⟨false,?_⟩
    change ‖(x : ℂ) * z + w‖ ≤ ‖(y : ℂ) * z + w‖
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_affine, norm_sq_affine]
    exact add_le_add (add_le_add_left h _)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy two_pos.le) hp)
  refine ⟨true,?_⟩
  change ‖(x : ℂ) * z + w‖ ≤ ‖-((y : ℂ) * z) + w‖
  rw [← neg_mul, ← Complex.ofReal_neg, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sq_affine, norm_sq_affine, neg_sq]
  exact add_le_add (add_le_add_left h _) (mul_le_mul_of_nonpos_right
    (mul_le_mul_of_nonneg_left ((neg_nonpos.mpr (hx.trans hxy)).trans hx) two_pos.le) hp)

theorem sign_exists {δ R : ℝ} (z w : ℂ) (hR : √(1-δ) * ‖z‖ ≤ R) (a d : ℝ) :
    ∃ neg, √(1-δ) * ‖(a:ℂ)*z + (d:ℂ)*w‖ ≤
      ‖(a:ℂ) * signed neg ((R:ℂ) * (Normal.parts z).2) + (d:ℂ) * ((√(1-δ):ℂ) * w)‖ := by
  let r := √(1-δ)
  let e := (Normal.parts z).2
  have he : (‖z‖ : ℂ) * e = z := Normal.polar_parts z
  obtain ⟨neg,hn⟩ := radial_choice (by positivity) hR ((a:ℂ) * e) ((d:ℂ) * ((r:ℂ) * w))
  have h₁ : (↑(r * ‖z‖) : ℂ) * ((a:ℂ) * e) + (d:ℂ) * ((r:ℂ) * w) =
      (r:ℂ) * ((a:ℂ)*z + (d:ℂ)*w) := by
    rw [Complex.ofReal_mul, mul_mul_mul_comm, he]
    ring
  have h₂ : signed neg ((R:ℂ) * ((a:ℂ) * e)) = (a:ℂ) * signed neg ((R:ℂ) * e) := by
    cases neg <;> simp [signed, mul_left_comm]
  refine ⟨neg,?_⟩
  change ‖(↑(r * ‖z‖) : ℂ) * ((a:ℂ) * e) + _‖ ≤ _ at hn
  rw [h₁, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _), h₂] at hn
  exact hn

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Push
end

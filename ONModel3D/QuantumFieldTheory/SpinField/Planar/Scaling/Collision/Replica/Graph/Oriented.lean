module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Graph.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Mean.Basic

/-! Even with signed vertical doses, simultaneous conjugation leaves
the action unchanged. The complex word therefore has its physical mean
on the real axis before taking any absolute values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open MeasureTheory NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Arm (labels)
open scoped ComplexConjugate

variable {I E : Type}

def oriented (s : Sample I) (p n : List (Bool × I)) : ℂ :=
  (p.map (spin s)).prod * conj (n.map (spin s)).prod

theorem oriented_re (s : Sample I) (p n : List (Bool × I)) :
    (oriented s p n).re = word (spin s) p n := rfl

theorem continuous_oriented (p n : List (Bool × I)) :
    Continuous (fun s => oriented s p n) := by
  have h (l : List (Bool × I)) : Continuous (fun s : Sample I => (l.map (spin s)).prod) := by
    induction l with
    | nil => exact continuous_const
    | cons a l ih => exact (continuous_spin a).mul ih
  exact (h p).mul (Complex.continuous_conj.comp (h n))

theorem pack_oriented (s : Sample I) (p n : List (Bool × I)) :
    ((labels p / labels n) (pack I s) : ℂ) = oriented s p n := by
  change ((labels p (pack I s) / labels n (pack I s) : Circle) : ℂ) = _
  rw [div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, pack_labels, pack_labels]
  rfl

variable [Fintype I] [Fintype E] (g : Graph I E)

theorem oriented_imaginary (v : I → ℝ) (p n : List (Bool × I)) :
    (∫ s, (oriented s p n).im * (tilt v s * weight g s)
      ∂(XY.product I).prod (XY.product I)) = 0 := by
  let q := labels p / labels n
  let F (z : Bool × I → Circle) :=
    XY.im (q z) * XY.angleWeight (double g 0 le_rfl).charge (coupling g v) 1 z
  have hc : Continuous F :=
    (XY.continuous_im.comp (map_continuous q)).mul (XY.continuous_angleWeight _ _ _)
  have hp := pack_preserving I
  have hz : (∫ z, F z ∂XY.product (Bool × I)) = 0 := XY.imaginary_zero _ _ _
  rw [← hp.map_eq, integral_map hp.aemeasurable hc.aestronglyMeasurable] at hz
  simpa only [F, q, XY.im, pack_oriented, pack_weight, weight] using hz

theorem physical_complex (v : I → ℝ) (p n : List (Bool × I)) :
    (∫ s, oriented s p n * ((tilt v s * weight g s : ℝ) : ℂ)
      ∂(XY.product I).prod (XY.product I)) / ((vacuum g 1 ^ 2 : ℝ) : ℂ) =
        (physical g v p n : ℂ) := by
  have hi : Integrable (fun s => oriented s p n * ((tilt v s * weight g s : ℝ) : ℂ))
      ((XY.product I).prod (XY.product I)) :=
    ((continuous_oriented p n).mul (Complex.continuous_ofReal.comp
      ((continuous_tilt v).mul (continuous_weight g)))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have hr := integral_re hi
  have him := integral_im hi
  simp only [RCLike.re_to_complex, RCLike.im_to_complex] at hr him
  apply Complex.ext
  · rw [Complex.div_ofReal_re, ← hr, Complex.ofReal_re, physical, mean_eq]
    simp only [Complex.re_mul_ofReal, oriented_re, mul_assoc]
  · rw [Complex.div_ofReal_im, ← him, Complex.ofReal_im]
    simp only [Complex.im_mul_ofReal, oriented_imaginary, zero_div]

theorem mean_oriented (v : I → ℝ) (p n : List (Bool × I)) (c : ℂ) :
    mean g (fun s => (c * oriented s p n).re * tilt v s) = c.re * physical g v p n := by
  have hc := continuous_oriented p n
  have hr : Continuous (fun s => c.re * ((oriented s p n).re * tilt v s)) := continuous_const.mul
    ((Complex.continuous_re.comp hc).mul (continuous_tilt v))
  have hi : Continuous (fun s => c.im * ((oriented s p n).im * tilt v s)) := continuous_const.mul
    ((Complex.continuous_im.comp hc).mul (continuous_tilt v))
  have hz : mean g (fun s => (oriented s p n).im * tilt v s) = 0 := by
    simp only [mean_eq, mul_assoc, oriented_imaginary, zero_div]
  simp only [Complex.mul_re, sub_mul, mul_assoc]
  rw [mean_sub g hr hi, mean_const_mul, mean_const_mul, hz, mul_zero, sub_zero]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
end

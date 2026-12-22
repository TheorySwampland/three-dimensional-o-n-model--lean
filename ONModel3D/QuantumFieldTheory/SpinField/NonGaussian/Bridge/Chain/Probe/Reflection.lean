module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe.Reading
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Gram

/-! Conjugation of all spins fixes the magnetic window. Its real powers therefore have zero expectation against the imaginary part of every oriented monomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe

open MeasureTheory Occupation
open scoped ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Graph I E} {q r w : I → ℝ} {a b x : I} {p n : I → ℕ}
    {T : Table I} {k m : ℕ}

open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LeeYang (projection mean continuous_projection)
open StatisticalMechanics.LayerBridge.Capacity (mean_add mean_const_mul)
open Prediction hiding unit
open Projection
open scoped ComplexConjugate

open XY XY.Current
omit [DecidableEq I] in
theorem imaginary (g : Graph I E) (w q : I → ℝ) (p n : I → ℕ) (k : ℕ) :
    mean (LY.energy g q) (fun σ => field w q σ ^ k * (Clone.term q p n (XY.points I σ)).im) = 0 := by
  let F (z : I → Circle) := (2*(planar w q z).re)^k * (Clone.term q p n z).im *
    angleWeight g.charge (g.weaken q) 1 z
  have hv (z : I → Circle) : planar w q z⁻¹ = conj (planar w q z) := by
    simp only [planar,Clone.amplitude,Pi.inv_apply,Circle.coe_inv_eq_conj,map_sum,map_mul,
      Complex.conj_ofReal]
  have hh (z : I → Circle) : Clone.term q p n z⁻¹ = conj (Clone.term q p n z) := by
    let P := monomial evaluation p / monomial evaluation n
    have hm : complexTest P z⁻¹ = conj (complexTest P z) := by
      change ((P z⁻¹:Circle):ℂ) = conj ((P z:Circle):ℂ)
      rw [map_inv,Circle.coe_inv_eq_conj]
    simp only [Clone.term,ContinuousMap.smul_apply,smul_eq_mul,map_mul,
      Complex.conj_ofReal]
    exact congrArg (_ * ·) hm
  have he (z : I → Circle) : F z⁻¹ = -F z := by
    have hu : angleWeight g.charge (g.weaken q) 1 z⁻¹ =
        angleWeight g.charge (g.weaken q) 1 z := by simp [angleWeight,XY.re]
    simp only [F,hv,hh,hu,Complex.conj_re,Complex.conj_im,mul_neg,neg_mul]
  have hi := integral_inv_eq_self F (XY.product I)
  simp only [he,integral_neg] at hi
  have hz := (XY.points_preserving I).integral_comp (XY.points I).measurableEmbedding F
  have hj (η : I → Spin 2) : Real.exp (LY.energy g q η) =
      angleWeight g.charge (g.weaken q) 1 (XY.points I η) := density_eq g q η
  rw [mean]
  simp_rw [field,← planar_re,hj]
  exact (div_eq_zero_iff.mpr (Or.inl (hz.trans (by linarith only [hi]))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Average.Walk
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone.Haar
public import ONModel3D.StatisticalMechanics.LeeYang.Interaction
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Phase

/-! The weakened XY graph is a Lee-Yang interaction. Its charged moments can be read with the same radii, even when positive and negative legs coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection

open MeasureTheory Sector Prediction
open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LeeYang (mean prior Admits projection)
open scoped InnerProductSpace ComplexConjugate
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q r w : I → ℝ} {a : I}

namespace LY
open StatisticalMechanics.LeeYang

def energy (q : I → ℝ) (σ : I → Spin 2) :=
  ∑ e, g.weaken q e * ⟪(σ (g.left e)).val, (σ (g.right e)).val⟫_ℝ

omit [DecidableEq I] in
theorem admits (q : I → ℝ) : Admits (N := 2) 0 (energy g q) := by
  have h₀ : Admits (N := 2) 0 (fun _ : I → Spin 2 => 0) := by
    have hz : linearField (N := 2) 0 (fun _ : I => fun _ => 0) = fun _ => 0 := by
      funext σ
      simp [linearField]
    rw [← hz]
    exact admits_field ..
  simpa only [zero_add] using! h₀.edges Finset.univ g.left g.right
    (J := g.weaken q) (fun e _ => g.weaken_nonneg q e)

omit [DecidableEq I] in
theorem partition_eq (q : I → ℝ) : partition (energy g q) = vacuum g q :=
  integral_density g q

omit [DecidableEq I] in
theorem moment_eq (q : I → ℝ) (p n : I → ℕ) :
    mean (energy g q) (fun σ => (Clone.term q p n (XY.points I σ)).re) = residual g q p n := by
  rw [mean,partition_eq,Sector.residual]
  congr 1
  have he (η : I → Spin 2) : Real.exp (energy g q η) =
      XY.angleWeight g.charge (g.weaken q) 1 (XY.points I η) := density_eq g q η
  simp_rw [he]
  let F (x : I → Circle) := (Clone.term q p n x).re * XY.angleWeight g.charge (g.weaken q) 1 x
  refine ((XY.points_preserving I).integral_comp (XY.points I).measurableEmbedding F).trans ?_
  simp only [F,Clone.term,ContinuousMap.smul_apply,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,XY.Current.complexTest_apply,pow_add,
    Finset.prod_mul_distrib,mul_assoc,integral_const_mul,tagged,XY.Current.ratePower,
    Function.comp_apply,XY.coefficient,XY.re]

end LY

def profile (w q : I → ℝ) : I → ℝ := fun i => w i * Real.sqrt (q i)

def planar (w q : I → ℝ) (z : I → Circle) := ∑ i, (w i:ℂ) * Clone.amplitude q z i

omit [DecidableEq I] in
theorem planar_re (w q : I → ℝ) (σ : I → Spin 2) :
    (planar w q (XY.points I σ)).re = projection (profile w q) 0 σ := by
  rw [planar,Complex.re_sum,projection]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((w i:ℂ) * ((Real.sqrt (q i):ℂ) * XY.complexCoord (σ i).val)).re = _
  have he : (XY.complexCoord (σ i).val).re = (σ i).val 0 := Residence.re_point _
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    profile,mul_assoc,he]

omit [Fintype I] [DecidableEq I] in
theorem profile_nonneg (hw : 0 ≤ w) (q : I → ℝ) : ∀ i, 0 ≤ profile w q i :=
  fun i => mul_nonneg (hw i) (Real.sqrt_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection
end

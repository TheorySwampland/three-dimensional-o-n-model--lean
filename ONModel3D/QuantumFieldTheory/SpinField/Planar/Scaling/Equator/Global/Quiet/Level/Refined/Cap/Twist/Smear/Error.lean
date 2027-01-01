module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Cut

/-! Pair the truncated vector with a test vector before integrating, so that a uniform orbit error costs only the kernel mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear

open Filter MeasureTheory Set
open Complex (I)
open Real (exp)
open scoped Topology Real ComplexConjugate

variable {n : ℕ} {z w : ℂ} {s t L : ℝ}
open UniqueCFT.Modular
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : StandardSubspace H} {x y v : H}

variable {a : ℝ → ℂ} {ε : ℝ}

theorem error (ha : Moderate a) (hL : 0 ≤ L) (hw : w = z ∨ w = z+height ∨ w = z-height)
    (h : ∀ t ∈ Icc (-L) L, ‖⟪unitary S (-t) x,y⟫_ℂ - a t‖ ≤ ε) (n : ℕ) :
    ‖⟪cut S n w L x,y⟫_ℂ - average a n w L‖ ≤ budget n z * ε := by
  have hp : 0 ≤ ε := (norm_nonneg _).trans (h 0 ⟨neg_nonpos.mpr hL,hL⟩)
  have hc : Continuous (fun t : ℝ => unitary S (-t) x) :=
    (motion_continuous S x).comp continuous_neg
  have hi : IntegrableOn (fun t => weight n w t * ⟪unitary S (-t) x,y⟫_ℂ) (Icc (-L) L) :=
    ((continuous_weight n w).mul (hc.inner continuous_const)).continuousOn.integrableOn_Icc
  rw [cut_inner,average,← integral_sub hi (integrable_product ha n w).integrableOn]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (limit n hw (Icc (-L) L)) hp)
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le ((integrable_weight n w).norm.mul_const ε).integrableOn
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left (h t ht) (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear
end

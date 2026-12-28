module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Scale

/-! Small-radius estimates with their exact exponents. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology RealInnerProductSpace

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial (Space Good Word state vector pairing inner_vector)

variable {K : Kernel 2} {Δ B h : ℝ} {μ : FieldLaw 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}


namespace PowerBound

variable {E : Type*} [NormedAddCommGroup E] {f g : ℝ → E} {α β : ℝ}

theorem congr (hf : PowerBound f α) (he : f =ᶠ[𝓝[>] 0] g) : PowerBound g α := by
  obtain ⟨C,hC⟩ := hf
  refine ⟨C, ?_⟩
  filter_upwards [he, hC] with t ht hc
  rwa [← ht]

theorem add (hf : PowerBound f α) (hg : PowerBound g α) :
    PowerBound (fun t => f t + g t) α := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨C+D, ?_⟩
  filter_upwards [hC, hD] with t hc hd
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add hc hd)

theorem sub (hf : PowerBound f α) (hg : PowerBound g α) :
    PowerBound (fun t => f t - g t) α := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨C+D, ?_⟩
  filter_upwards [hC, hD] with t hc hd
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add hc hd)

theorem const_mul {f : ℝ → ℝ} (hf : PowerBound f α) (c : ℝ) :
    PowerBound (fun t => c * f t) α := by
  obtain ⟨C,hC⟩ := hf
  refine ⟨‖c‖ * C, ?_⟩
  filter_upwards [hC] with t hc
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)

theorem scale (hf : PowerBound f α) {r : ℝ} (hr : 0 < r) :
    PowerBound (fun t => f (r*t)) α := by
  obtain ⟨C,hC⟩ := hf
  refine ⟨C * r ^ α, ?_⟩
  filter_upwards [self_mem_nhdsWithin, (UniqueCFT.tendsto_pos_mul_zero hr).eventually hC]
    with t ht hc
  rw [Real.mul_rpow hr.le (show 0 < t from ht).le, ← mul_assoc] at hc
  exact hc

theorem square (hf : PowerBound f α) : PowerBound (fun t => f (t*t)) (2*α) := by
  obtain ⟨C,hC⟩ := hf
  refine ⟨C, ?_⟩
  filter_upwards [self_mem_nhdsWithin, (double_positive one_pos).eventually hC] with t ht hc
  rw [one_mul, ← sq, ← Real.rpow_natCast_mul (show 0 < t from ht).le, Nat.cast_ofNat] at hc
  rwa [← sq]

theorem of_norm_sq (hf : PowerBound (fun t => ‖f t‖ ^ 2) (2 * α)) : PowerBound f α := by
  obtain ⟨C,hC⟩ := hf
  refine PowerBound.of_sq ⟨C, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hC] with t ht hc
  rw [← sq, ← Real.rpow_natCast_mul (show 0 < t from ht).le]
  simpa only [Real.norm_of_nonneg (sq_nonneg _), Nat.cast_ofNat] using hc

theorem inner [InnerProductSpace ℝ E] (hf : PowerBound f α) (hg : PowerBound g β) :
    PowerBound (fun t => ⟪f t,g t⟫) (α+β) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨C*D, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hC, hD] with t ht hc hd
  rw [Real.rpow_add (show 0 < t from ht), mul_mul_mul_comm]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul hc hd (norm_nonneg _) ((norm_nonneg _).trans hc))

end PowerBound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive
end

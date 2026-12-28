module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Monotone

/-! A power bound at arbitrarily small widths gives a comparison at
every pair of widths in the radial chart. At the larger width the
radial norm is continuous in the geometry, so a compact family of
geometries has a common constant in the estimate. -/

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


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℝ → E} {r α x y : ℝ}

def PowerBound {E : Type*} [Norm E] (f : ℝ → E) (α : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖f t‖ ≤ C * t ^ α

theorem Balanced.convex (h : Balanced r f f) (hr : 0 < r) (α : ℝ) :
    GeometricConvex (fun t => ‖f (r*t)‖ / (r*t) ^ α) := by
  intro x hx hx' y hy hy' z hz he
  have hz' : z ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [he, one_pow]
    exact (mul_le_of_le_one_left hy.le hx'.le).trans hy'.le
  have hs : (r*z)^2 = r*x*(r*y) := by rw [mul_pow, he]; ring
  have hw : ((r*z)^α)^2 = (r*x)^α * (r*y)^α := by
    rw [← Real.rpow_mul_natCast (mul_pos hr hz).le, mul_comm α,
      Real.rpow_natCast_mul (mul_pos hr hz).le, hs, Real.mul_rpow (by positivity) (by positivity)]
  have hi := h _ _ _ (mul_pos hr hx) (mul_le_of_le_one_right hr.le hx'.le)
    (mul_pos hr hy) (mul_le_of_le_one_right hr.le hy'.le)
    (mul_pos hr hz) (mul_le_of_le_one_right hr.le hz') hs
  dsimp only
  rw [div_pow, hw, ← real_inner_self_eq_norm_sq, ← hi, div_mul_div_comm]
  exact div_le_div_of_nonneg_right (real_inner_le_norm _ _) (by positivity)

theorem PowerBound.compare (hb : PowerBound f α) (h : Balanced r f f)
    (hx : 0 < x) (hxy : x ≤ y) (hyr : y < r) :
    ‖f x‖ / x ^ α ≤ ‖f y‖ / y ^ α := by
  obtain ⟨C, hC⟩ := hb
  have hy := hx.trans_le hxy
  have hr := hy.trans hyr
  have hp : Subpower (fun t => ‖f (r*t)‖ / (r*t) ^ α) := by
    apply Subpower.of_bound (C := C)
    filter_upwards [self_mem_nhdsWithin, (UniqueCFT.tendsto_pos_mul_zero hr).eventually hC]
      with t ht hf
    have hrt := mul_pos hr (show 0 < t from ht)
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (Real.rpow_pos_of_pos hrt _)]
    exact hf
  have hm := (h.convex hr α).monotone (fun t ht _ => by positivity) hp
  have hu : x / r ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨div_pos hx hr, (div_lt_one hr).mpr (hxy.trans_lt hyr)⟩
  have hv : y / r ∈ Set.Ioo (0:ℝ) 1 := ⟨div_pos hy hr, (div_lt_one hr).mpr hyr⟩
  simpa only [mul_div_cancel₀ _ hr.ne'] using hm hu hv (div_le_div_of_nonneg_right hxy hr.le)

omit [InnerProductSpace ℝ E] in
theorem PowerBound.of_sq (h : ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ),
    ‖f t‖ ^ 2 ≤ C * (t*t) ^ α) : PowerBound f α := by
  obtain ⟨C, hC⟩ := h
  refine ⟨Real.sqrt C, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hC] with t ht h'
  change 0 < t at ht
  refine (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans h')).mpr h' |>.trans_eq ?_
  rw [Real.sqrt_mul' _ (by positivity), Real.mul_rpow ht.le ht.le,
    ← sq, Real.sqrt_sq (by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.TimeEstimate

/-! The final OS II VI.2 depth selection works for a single full
time stage, uniformly over all ordered words. This adapts the raw
normalized growth argument from the fixed OSReconstruction library
(ModularPhysics contributors, Apache-2.0). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction

open OSReconstruction OSReconstruction.OSIIChapterV

variable {k t β : ℕ} {α : ℝ} {A : OSIITimeContinuationStage 2 k}

/-- The normalized point estimates on the successive angular domains,
with arity-independent t, β and α. -/
def NormalizedPoints (A : OSIITimeContinuationStage 2 k) (t β : ℕ) (α : ℝ) : Prop :=
  ∀ (j : ℕ) (ε : ℝ), 0 < ε → ∀ z ∈ osiiTimeArgumentCarrier
    (osiiRawStrictGeneratedLogarithmicBase k j),
    OSIIEquation621WeightedL1PointBoundData
      ((A.vi2Equation621NormalizedStage t ε).distribution z) (k*t) α β j

namespace NormalizedPoints

variable [NeZero k]

theorem global_bound (hp : NormalizedPoints A t β α) (hα : 0 ≤ α)
    {z : OSIITimeGapSpace k} (hz : z ∈ osiiTimeRightHalfPlane k)
    (χ : SchwartzMap (Section43SpatialSpace 2 k) ℂ) :
    ‖A.distribution z χ‖ ≤ osiiVI2NormalizedRawGlobalCoefficient α t β k *
      (1 + ‖z‖) ^ (k*t + osiiVI2DepthDegree β k) *
      (1 + (osiiTimeBoundaryDistance k z)⁻¹) ^ (k*t + osiiVI2DepthDegree β k) *
      osiiSpatialPolynomialWeightedL1 (k*t) (section43SpatialFlatSchwartzCLE 2 k χ) := by
  have hk := Nat.pos_of_ne_zero (NeZero.ne k)
  have hd := osiiTimeBoundaryDistance_pos hk hz
  have hs := osiiVI2SelectedDepthConstant_pos k
  obtain ⟨j,hj,hbound⟩ := exists_rawStage_canonicalUnshift_depthFactor_le β hz
  have hn := (hp j _ (osiiVI2CanonicalEpsilon_pos hk hz) _ hj).norm_distribution_le χ
  refine (A.norm_distribution_le_of_equation621Normalized_canonical hk t hz χ _ hn).trans ?_
  have hχ := osiiSpatialPolynomialWeightedL1_nonneg (p := k*t) (section43SpatialFlatSchwartzCLE 2 k χ)
  unfold osiiVI2ArityDepthMajorant
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (by positivity)) hχ)
    (by positivity)).trans_eq ?_
  simp only [osiiVI2NormalizedRawGlobalCoefficient,pow_add]
  ring

def bound (hp : NormalizedPoints A t β α) (hα : 0 ≤ α)
    (ha : A.carrier = osiiTimeRightHalfPlane k) : OSIIFullTimeStageVladimirovGrowthData A := by
  let L := OSIIEquation621WeightedL1Section43BoundData.explicitIndexPreserving 2 k (k*t)
  let C := osiiVI2NormalizedRawGlobalCoefficient α t β k
  have hC : 0 ≤ C := osiiVI2NormalizedRawGlobalCoefficient_nonneg hα t β k
  refine {
    fullCarrier := ha
    spatialSeminorms := L.spatialSeminorms
    constant := (C+1) * L.constant
    constant_pos := mul_pos (by linarith) L.constant_pos
    polynomialDegree := k*t + osiiVI2DepthDegree β k
    boundaryDegree := k*t + osiiVI2DepthDegree β k
    bound := ?_ }
  intro z hz χ
  have hd := osiiTimeBoundaryDistance_pos (Nat.pos_of_ne_zero (NeZero.ne k)) hz
  have hc := L.constant_pos
  have hχ := L.bound χ
  have hχ₀ := osiiSpatialPolynomialWeightedL1_nonneg (p := k*t) (section43SpatialFlatSchwartzCLE 2 k χ)
  refine (hp.global_bound hα hz χ).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 from zero_le_one))
      (by positivity)) (by positivity)) hχ hχ₀ (by positivity)).trans_eq ?_
  unfold C
  ring

theorem estimate (hp : NormalizedPoints A t β α) (hα : 0 ≤ α)
    (ha : A.carrier = osiiTimeRightHalfPlane k) :
    TimeFamily.Estimate (hp.bound hα ha) (t + 2*β + 3) (15*β + 3*t + 14) (α+1) := by
  have hk := Nat.pos_of_ne_zero (NeZero.ne k)
  have hd : k*t + osiiVI2DepthDegree β k ≤ k*(t+2*β+3) := by
    unfold osiiVI2DepthDegree
    nlinarith
  refine ⟨?_,hd,hd,?_,?_⟩
  · let L := OSIIEquation621WeightedL1Section43BoundData.explicitIndexPreserving 2 k (k*t)
    change (osiiVI2NormalizedRawGlobalCoefficient α t β k + 1) * L.constant ≤ _
    have hplus : osiiVI2NormalizedRawGlobalCoefficient α t β k + 1 ≤
        (α+1) * 3 ^ ((15*β+t)*k*k) := by
      rw [add_mul,one_mul]
      exact add_le_add (osiiVI2NormalizedRawGlobalCoefficient_le_three_pow hα t β k)
        (one_le_pow₀ (by norm_num))
    refine (mul_le_mul hplus (explicitWeightedL1Constant_le_three_pow 2 k (k*t))
      L.constant_pos.le (by positivity)).trans ?_
    rw [mul_assoc,← pow_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_right₀ (by norm_num)
    have hkk := Nat.le_mul_of_pos_right k hk
    nlinarith [Nat.mul_le_mul_left (2*t+14) hkk]
  · change (Finset.Iic (k*t+(k*2+1),0)).sup Prod.fst ≤ _
    apply Finset.sup_le
    intro i hi
    exact (Finset.mem_Iic.mp hi).1.trans (by nlinarith)
  · change (Finset.Iic (k*t+(k*2+1),0)).sup Prod.snd ≤ _
    apply Finset.sup_le
    intro i hi
    exact (Finset.mem_Iic.mp hi).2.trans (Nat.zero_le _)

end NormalizedPoints
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
end

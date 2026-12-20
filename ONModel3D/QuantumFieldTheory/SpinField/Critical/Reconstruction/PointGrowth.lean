module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.TimeEstimate
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.TimeStage

/-! The spatial L¹ estimate in (7) of the ordered-time argument.
The explicit flat-space integral bound costs at most 2k+1 spatial
weights and no derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction

open OSReconstruction

variable {N : ℕ+} {k r : ℕ} {C : ℝ}

def pointBound (hC : 0 < C) (K : Vacuum.TimeKernel k C r) :
    OSIIFullTimeStageVladimirovGrowthData K.stage := by
  let L := OSIIEquation621WeightedL1Section43BoundData.explicitIndexPreserving 2 k 0
  refine {
    fullCarrier := rfl
    spatialSeminorms := L.spatialSeminorms
    constant := C * 3^(r*k*k) * L.constant
    polynomialDegree := k+1
    boundaryDegree := 2*(k+1)
    constant_pos := mul_pos (by positivity) L.constant_pos
    bound := ?_ }
  intro z hz χ
  have hδ : 0 ≤ osiiTimeBoundaryDistance k z := Metric.infDist_nonneg
  refine (K.norm_stage_le hz χ).trans ?_
  refine (mul_le_mul_of_nonneg_left (L.bound χ) (by positivity)).trans_eq ?_
  ring

theorem pointEstimate (hC : 0 < C) (K : Vacuum.TimeKernel k C r) (hk : 0 < k) :
    TimeFamily.Estimate (pointBound hC K) 4 (r+14) C := by
  refine ⟨?_,by change k+1 ≤ k*4; omega,by change 2*(k+1) ≤ k*4; omega,?_,?_⟩
  · change C * 3^(r*k*k) *
      (OSIIEquation621WeightedL1Section43BoundData.explicitIndexPreserving 2 k 0).constant ≤ _
    refine (mul_le_mul_of_nonneg_left (explicitWeightedL1Constant_le_three_pow 2 k 0)
      (by positivity)).trans ?_
    rw [mul_assoc,← pow_add]
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith [Nat.le_mul_of_pos_right k hk])
  · change (Finset.Iic (0+(k*2+1),0)).sup Prod.fst ≤ _
    apply Finset.sup_le
    intro j hj
    exact (Finset.mem_Iic.mp hj).1.trans (by omega)
  · change (Finset.Iic (0+(k*2+1),0)).sup Prod.snd ≤ _
    apply Finset.sup_le
    intro j hj
    exact (Finset.mem_Iic.mp hj).2.trans (Nat.zero_le _)

abbrev PointKernels (N : ℕ+) (C : ℝ) (r : ℕ) :=
  (k : ℕ) → (Fin (k+1) → Fin N) → Vacuum.TimeKernel k C r

def PointKernels.family (K : PointKernels N C r) (hC : 0 < C) : TimeFamily N where
  stage k l := (K k l).stage
  bound k l := pointBound hC (K k l)

theorem PointKernels.uniform (K : PointKernels N C r) (hC : 0 < C) :
    (K.family hC).Uniform :=
  ⟨4,r+14,C,hC,fun _ hk l => pointEstimate hC (K _ l) hk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
end

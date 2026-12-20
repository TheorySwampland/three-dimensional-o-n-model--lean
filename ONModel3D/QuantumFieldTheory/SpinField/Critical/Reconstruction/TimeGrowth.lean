module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.TimeCoordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Ordered
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.TimeSlice

/-! The quantitative OS II estimate in the public growth seminorm.
The labels play no role in the constants, the estimates stay uniform
at all arities, and the one-point distribution is zero by centering. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.TimeFamily

open OSReconstruction QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom

def order (p : ℕ) := 2*p + 2 + osiiFiberWeightLoss 3

def rate (p r : ℕ) : ℝ := (3 : ℝ) ^ (r+6*p+7) * ((3 : ℝ) ^ (4*order p)) ^ 3

theorem rate_pos (p r : ℕ) : 0 < rate p r := by unfold rate; positivity

theorem Estimate.full {k p r : ℕ} {C : ℝ} [NeZero k] {A : OSIITimeContinuationStage 2 k}
    {G : OSIIFullTimeStageVladimirovGrowthData A} (h : Estimate G p r C) (hC : 0 < C)
    (B : OSIIFullTimeStageTemperedBoundaryData A) (f : Test 2 (k+1)) :
    ‖B.reducedBoundary (diffVarReduction 2 k f)‖ ≤
      (2 * osiiFiberConstant 3 * C) * rate p r ^ ((k+1)^2) *
        growthSeminorm ((k+1)*order p) f := by
  let F := diffVarReduction 2 k f
  let Φ := nPointTimeSpatialSchwartzCLE 2 k F
  have hnative : B.reducedBoundary F = B.timeSpatialBoundary Φ := by
    change B.reducedBoundary F = B.reducedBoundary
      ((nPointTimeSpatialSchwartzCLE 2 k).symm (nPointTimeSpatialSchwartzCLE 2 k F))
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have ht := h.timeSpatial hC B Φ
  rw [← hnative] at ht
  have he : (3 : ℝ) ^ ((r+6*p+7)*k*k) ≤ ((3 : ℝ) ^ (r+6*p+7)) ^ ((k+1)^2) := by
    rw [← pow_mul,mul_assoc]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by nlinarith))
  refine ht.trans ((mul_le_mul (mul_le_mul_of_nonneg_left he hC.le)
    (coordinate_bound (2*p+2) f) (apply_nonneg _ _) (by positivity)).trans_eq ?_)
  unfold rate order
  rw [mul_pow,pow_right_comm ((3 : ℝ) ^ (4 * (2*p+2 + osiiFiberWeightLoss 3))) 3]
  ring

theorem growth {N : ℕ+} {M : MomentFamily N} (S : TimeFamily N)
    (hs : S.Supported) (he : S.Edges M) (hu : S.Uniform)
    (hos : IsOSMultiplet M) (h1 : ∀ l, M 1 l = 0) : (S.reduced hs).Growth := by
  obtain ⟨p,r,C,hC,hest⟩ := hu
  have hf := osiiFiberConstant_nonneg 3
  have hA : 0 ≤ 2 * osiiFiberConstant 3 * C := by positivity
  have hB := rate_pos p r
  refine ⟨order p,2 * osiiFiberConstant 3 * C + 1,rate p r,
    by unfold order; omega,by positivity,hB,?_⟩
  intro n hn l f
  have hq := growth_nonneg (n*order p) f
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ k =>
    cases k with
    | zero =>
      have hz := (S.ordered hs he).one_zero hos h1 l
      change ‖(S.reduced hs).full 1 l f‖ ≤ _
      rw [hz,zero_apply,norm_zero]
      exact mul_nonneg (by positivity) hq
    | succ k =>
      have hb := (hest _ (Nat.succ_pos k) l).full hC
        (S.bound (k+1) l).toTemperedBoundaryDataAllArity f
      exact hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)) hq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.TimeFamily
end

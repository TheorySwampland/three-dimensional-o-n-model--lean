module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.TimeFamily
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSIIQuantitativeBoundary

/-! Arity-linear orders and one quadratic exponential prefactor for
the entire word family. Apply the fixed Chapter VI coupled-boundary
estimate to the same temporal distribution used in the spectral
construction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.TimeFamily

open OSReconstruction QFTInfra.Foundation

variable {N : ℕ+} {k : ℕ} {A : OSIITimeContinuationStage 2 k}

/-- Quantitative information needed at a single nonzero gap arity. -/
structure Estimate (G : OSIIFullTimeStageVladimirovGrowthData A)
    (p r : ℕ) (C : ℝ) : Prop where
  coefficient : G.constant ≤ C * 3 ^ (r*k*k)
  polynomial : G.polynomialDegree ≤ k*p
  boundary : G.boundaryDegree ≤ k*p
  weight : G.spatialSeminorms.sup Prod.fst ≤ k*p
  derivative : G.spatialSeminorms.sup Prod.snd ≤ k*p

def Uniform (S : TimeFamily N) : Prop :=
  ∃ (p r : ℕ) (C : ℝ), 0 < C ∧
    ∀ k, 0 < k → ∀ l, Estimate (S.bound k l) p r C

namespace Estimate

variable {G : OSIIFullTimeStageVladimirovGrowthData A} {p r : ℕ} {C : ℝ} [NeZero k]

theorem indices (h : Estimate G p r C) :
    G.coupledBoundaryIndices ⊆ Finset.Iic (k*(2*p+2),k*(2*p+2)) := by
  have hk := Nat.pos_of_ne_zero (NeZero.ne k)
  have hp := h.polynomial
  have hb := h.boundary
  have hw := h.weight
  have hd := h.derivative
  have he : k*(2*p+2) = 2*(k*p)+2*k := by ring
  unfold OSIIFullTimeStageVladimirovGrowthData.coupledBoundaryIndices
  apply Finset.Iic_subset_Iic.mpr
  exact ⟨by dsimp; omega,by dsimp; omega⟩

theorem coefficient_le (h : Estimate G p r C) (hC : 0 < C) :
    G.coupledBoundaryConstant (fun _ => 1) * ((2*G.boundaryDegree + 2 : ℕ) : ℝ) ≤
      C * 3 ^ ((r+6*p+7)*k*k) := by
  have hk := Nat.pos_of_ne_zero (NeZero.ne k)
  have he : r*k*k + (2*G.polynomialDegree + 3*G.boundaryDegree +
      G.spatialSeminorms.sup Prod.fst + 3*k + 4) ≤ (r+6*p+7)*k*k := by
    have ht : k*p + k ≤ (k*p+k)*k := Nat.le_mul_of_pos_right _ hk
    nlinarith [h.polynomial,h.boundary,h.weight,Nat.le_mul_of_pos_right k hk]
  refine G.coupledBoundaryConstant_unit_le.trans ?_
  refine (mul_le_mul_of_nonneg_right h.coefficient (by positivity)).trans ?_
  rw [mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) he) hC.le

theorem timeSpatial (h : Estimate G p r C) (hC : 0 < C)
    (B : OSIIFullTimeStageTemperedBoundaryData A)
    (F : SchwartzMap (Section43TimeSpatialSpace 2 k) ℂ) :
    ‖B.timeSpatialBoundary F‖ ≤ C * 3 ^ ((r+6*p+7)*k*k) *
      (Finset.Iic (k*(2*p+2),k*(2*p+2))).sup
        (schwartzSeminormFamily ℝ (Section43TimeSpatialSpace 2 k) ℂ) F := by
  have hb := G.norm_timeSpatialBoundary_le_of_pos B _ (osiiUnitDirection_mem k) F
  rw [osiiSchwartzComplexFinsetSup_eq_real] at hb
  exact hb.trans (mul_le_mul (h.coefficient_le hC)
    (Seminorm.le_def.mp (Finset.sup_mono h.indices) F) (apply_nonneg _ _) (by positivity))

end Estimate
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.TimeFamily
end

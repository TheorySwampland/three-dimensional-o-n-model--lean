module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.TimeEstimate
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSIIQuantitativeCoordinates
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSIIOriginalGrowth
import OSReconstruction.Adapter.Euclidean

/-! Quantitative change of coordinates for mixed words. Absorb the
time-space splitting, basepoint integration and coordinate derivatives
into a common quadratic exponential. The spatial dimension is two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.TimeFamily

open OSReconstruction QFTInfra.Foundation QFTInfra.WickRotationReconstruction

theorem coordinate_factor {n a w : ℕ} (x : ℝ) (hx : 0 ≤ x) (hb : x ≤ 4*n)
    (ha : a ≤ n*w) : x ^ a ≤ ((3 : ℝ) ^ (4*w)) ^ (n^2) := by
  have ht : x ≤ (3 : ℝ) ^ (4*n) := hb.trans (by exact_mod_cast natCast_le_three_pow (4*n))
  refine (pow_le_pow_left₀ hx ht a).trans ?_
  rw [← pow_mul,← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  exact (Nat.mul_le_mul_left (4*n) ha).trans_eq (by ring)

theorem growth_nonneg {n : ℕ} (r : ℕ) (f : Test 2 n) : 0 ≤ growthSeminorm r f := by
  rw [← seminorm_eq]
  exact osiiOriginalNPointSeminorm_nonneg _ _ _ _

theorem coordinate_bound {k : ℕ} (L : ℕ) (f : Test 2 (k+1)) :
    let w := L + osiiFiberWeightLoss 3
    let E := ((3 : ℝ) ^ (4*w)) ^ ((k+1)^2)
    (Finset.Iic (k*L,k*L)).sup (schwartzSeminormFamily ℝ (Section43TimeSpatialSpace 2 k) ℂ)
        (nPointTimeSpatialSchwartzCLE 2 k (diffVarReduction 2 k f)) ≤
      E * (2 * osiiFiberConstant 3 * E * (E * growthSeminorm ((k+1)*w) f)) := by
  intro w E
  let h := osiiFiberWeightLoss 3
  have horder : k*L+h ≤ (k+1)*w := by
    change k*L+h ≤ (k+1)*(L+h)
    nlinarith
  have hq : (↑(k+1 : ℕ) * (↑(2 : ℕ) + 1) + 1 : ℝ) ^ ((k+1)*w) ≤ E :=
    coordinate_factor _ (by positivity) (by push_cast; linarith) le_rfl
  have h1 : (↑k * ↑(2 : ℕ) + 1 : ℝ) ^ (k*L) ≤ E :=
    coordinate_factor _ (by positivity) (by push_cast; linarith)
      ((Nat.le_add_right _ h).trans horder)
  have h2 : (2 * (↑k+2) : ℝ) ^ (k*L+h) ≤ E :=
    coordinate_factor _ (by positivity) (by push_cast; linarith) horder
  have h0 := osiiFiberConstant_nonneg 3
  have hE : 0 ≤ E := by unfold E; positivity
  have hnew : (Finset.Iic (k*L+h,k*L+h)).sup
      (schwartzSeminormFamily ℝ (Config 2 (k+1)) ℂ) f ≤ E * growthSeminorm ((k+1)*w) f := by
    have hm : (Finset.Iic (k*L+h,k*L+h)).sup
        (schwartzSeminormFamily ℝ (Config 2 (k+1)) ℂ) f ≤
        osArityLinearSchwartzSeminorm 2 (k+1) w f :=
      Seminorm.le_def.mp (Finset.sup_mono (Finset.Iic_subset_Iic.mpr
        (show (k*L+h,k*L+h) ≤ ((k+1)*w,(k+1)*w) from ⟨horder,horder⟩))) f
    have hb := osArityLinearSchwartzSeminorm_le_original 2 (k+1) w f
    rw [seminorm_eq] at hb
    exact hm.trans (hb.trans (mul_le_mul_of_nonneg_right hq (growth_nonneg _ f)))
  refine (squareSeminorm_timeSpatial_le 2 k (k*L) (diffVarReduction 2 k f)).trans ?_
  refine mul_le_mul h1 ?_ (apply_nonneg _ _) hE
  refine (squareSeminorm_diffVarReduction_le 2 k (k*L) f).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) hnew
    (apply_nonneg _ _) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.TimeFamily
end

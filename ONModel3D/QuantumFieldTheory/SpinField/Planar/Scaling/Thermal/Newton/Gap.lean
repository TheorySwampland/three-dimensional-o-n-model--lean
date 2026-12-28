module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Gaussian
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Rotation.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Moment

/-! A sharp-box charge gap for the actual temperature implies a deficit
for the smooth plateau. The fourth-cumulant sign is taken directly from
the free state, including in subcritical rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open NonGaussian NonGaussian.Mesh
open Decay.Flat (mesh mesh_le_one meshRadius_mesh)
open scoped Topology

variable {D : ℝ} {P : FieldLaw 2}

private theorem variance_lower (b : Band) (R : ℕ) :
    (R : ℝ)^3 * boxSum (XY.freeState b) R / 2 ≤ boxVariance (XY.freeState b) R :=
  le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _)
    (positive (in_band b.property) _).le) (by norm_num)) ((input b).boxVariance_lower R)

/-- The normalized complex gap uses the squared variance in its own
row. Internal rotation turns it into the one-coordinate deficit. -/
theorem gap_eq (b : Band) {R : ℕ} (hR : 0 < R) :
    Charge.gap (XY.freeState b) R =
      boxDeficit (XY.freeState b) R / boxVariance (XY.freeState b) R ^ 2 / 3 := by
  let ν := XY.freeState b
  have hi : Input ν := input b
  have hp : 0 < boxSum ν R := positive (in_band b.property) _
  have hv : 0 < boxVariance ν R := lt_of_lt_of_le (by positivity) (variance_lower b R)
  have hvar : Charge.variance ν R = 2 * boxVariance ν R := by
    rw [Charge.variance_eq_spinForm hi.reflected.stationary]
    simp only [boxVariance, boxReading_eq,
      hi.symmetric.integral_weightedSpin_sq hi.reflected.stationary]
    norm_num
    ring
  have hw : ‖(Charge.weight ν R : ℂ)‖ ^ 4 = ((2 * boxVariance ν R) ^ 2)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, show 4 = 2 * 2 from rfl, pow_mul, sq_abs,
      Charge.weight, hvar, inv_pow, Real.sq_sqrt (by positivity), inv_pow]
  change Charge.gap ν R = boxDeficit ν R / boxVariance ν R ^ 2 / 3
  simp only [Charge.gap, Charge.window, norm_mul, mul_pow, hw, integral_const_mul,
    Charge.integral_total_fourth hi.symmetric, boxDeficit]
  field_simp
  ring

/-- Restrict the nonnegative series for the plateau deficit to the
sharp box of radius `2^j`. -/
theorem deficit_le (b : Band) (j : ℕ) :
    boxDeficit (XY.freeState b) (2^j) /
        ((((2^j : ℕ) : ℝ)^3 * boxSum (XY.freeState b) (2^j)) ^ 2) ≤
      -fourthCumulant (row b j) first (fun _ => plateau) := by
  let ν := XY.freeState b
  let R := (2 : ℕ)^j
  let a := mesh j
  have hR : meshRadius a = R := meshRadius_mesh j
  have hi := input b
  have hg := hi.positive.twoPoint_nonneg
  have hp := amplitude_pos hg (meshRadius_pos a)
  have hone (x : ↥(box R)) : sampleCoeff ν a plateau x.val = amplitude ν R := by
    have hmem : x.val ∈ box (2 * meshRadius a) := by
      rw [hR]
      have hz : (0 : Site) ∈ box R := by simp [box, Fintype.mem_piFinset]
      simpa only [add_zero] using add_mem_double_box x.property hz
    rw [sampleCoeff, plateau_sample (mesh_le_one j) hmem, mul_one, hR]
  have hpow : amplitude ν R ^ 4 = (((R : ℝ)^3 * boxSum ν R)^2)⁻¹ := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, amplitude, inv_pow, Real.sq_sqrt
      (mul_nonneg (by positivity) (susceptibility_pos hg _).le), inv_pow,
      NonGaussian.Threshold.boxSum_eq]
  have ha (x : Site) : 0 ≤ sampleCoeff ν a plateau x := mul_nonneg hp.le (plateau_nonneg _)
  have hF := normalized_of_lattice (isLatticeField (N := 2) (varianceUnit ν hg))
  have hs := (hi.hasSum_cumulant hF (mesh_le_one j) (fun _ => plateau)).neg
  have hle := hs.summable.sum_le_tsum (Finset.univ.map (tupleEmbedding 4 (box R)))
    (fun x _ => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (Finset.prod_nonneg fun _ _ => ha _)
      (free_latticeCumulant_nonpos (in_band b.property).1.le x)))
  rw [hs.tsum_eq, Finset.sum_map] at hle
  refine le_trans ?_ hle
  change boxDeficit ν R / ((R : ℝ)^3 * boxSum ν R)^2 ≤ _
  rw [div_eq_mul_inv, ← hpow, mul_comm, boxDeficit_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have he : (∏ i, sampleCoeff ν a plateau (tupleEmbedding 4 (box R) x i)) =
      amplitude ν R ^ 4 := by
    change (∏ i, sampleCoeff ν a plateau (x i).val) = _
    simp only [hone, Fin.prod_const]
  rw [mul_neg]
  exact le_of_eq (by rw [← he]; rfl)

/-- The comparison constant is uniform down to half the threshold. -/
theorem gap_le (b : Band) (j : ℕ) :
    3 * Charge.gap (XY.freeState b) (2^j) ≤
      4 * -fourthCumulant (row b j) first (fun _ => plateau) := by
  let R := (2 : ℕ)^j
  let ν := XY.freeState b
  have hp : 0 < boxSum ν R := positive (in_band b.property) _
  have hR : 0 < R := pow_pos (by decide) _
  have hn : 0 ≤ boxDeficit ν R := by
    rw [boxDeficit_eq_sum]
    exact Finset.sum_nonneg fun _ _ =>
      neg_nonneg.mpr (free_latticeCumulant_nonpos (in_band b.property).1.le _)
  rw [gap_eq b hR, mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (deficit_le b j) (by norm_num))
  refine le_trans (div_le_div_of_nonneg_left hn (by positivity)
    (pow_le_pow_left₀ (by positivity) (variance_lower b R) 2)) ?_
  rw [div_pow, div_div_eq_mul_div]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

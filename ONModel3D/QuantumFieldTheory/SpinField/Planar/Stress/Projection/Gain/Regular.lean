module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Arm
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Unit

/-!
# Strict relative susceptibility growth from the scaling limit
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement


open Critical Critical.Interaction Scaling Filter
open MeasureTheory NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

/-- On the reciprocal integer mesh the variance unit gives the exact
density in the same integer box. -/
private theorem lower_unit (hν : IsFreeBoundaryState betaChi ν) (R : ℕ+)
    {a : ℝ} (ha : (varianceUnit ν (NonGaussian.Mesh.input_of_free hν).positive.twoPoint_nonneg
      (inverseWidth R)).val ≤ a) :
    (R.val : ℝ)^3 ≤ a^2 * boxSum ν R.val := by
  let hg := (NonGaussian.Mesh.input_of_free hν).positive.twoPoint_nonneg
  let u := varianceUnit ν hg (inverseWidth R)
  have hp : (0:ℝ) < R.val := Nat.cast_pos.mpr R.pos
  have hx : (inverseWidth R).val ^ 3 * u.val = Critical.amplitude ν R.val := by
    have hr : meshRadius (inverseWidth R) = R.val := meshRadius_reciprocal _ R.pos
    exact (cell_volume_mul_unit hg (inverseWidth R)).trans (congrArg (Critical.amplitude ν) hr)
  have he : ((inverseWidth R).val ^ 3 * u.val)^2 * ((R.val : ℝ)^3 * boxSum ν R.val) = 1 := by
    rw [hx]
    exact amplitude_sq_mul hg R.pos
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ u.property.le ha 2) (Threshold.boxSum_pos hν _).le)
  calc
    (R.val : ℝ)^3 = 1 * (R.val : ℝ)^3 := (one_mul _).symm
    _ = u.val ^ 2 * boxSum ν R.val := by
      rw [← he]
      change (((R.val : ℝ)⁻¹ ^ 3 * u.val)^2 * _ * _) = _
      field_simp


private theorem relative (R : ℕ+)
    {p B L : ℝ} (hL : 0 < L)
    (hu : (R.val : ℝ)^3 ≤ (B*(z (inverseWidth R)).val)^2 * boxSum ν R.val)
    (hb : ∀ r : ℕ, 0 < r → (inverseWidth R).val * (r : ℝ) ≤ 1 →
      (z (inverseWidth R)).val ^ 2 * (boxSum ν r / (r : ℝ)^3) ≤
        L * ((inverseWidth R).val * (r : ℝ)) ^ (-p)) :
    Charge.Regular (boxSum ν) (3-p) (L*B^2) R.val := by
  intro r hr hle
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hR : (0:ℝ) < R.val := Nat.cast_pos.mpr R.pos
  have he : (inverseWidth R).val * (r : ℝ) = (r : ℝ)/R.val := inv_mul_eq_div _ _
  have hs := hb r hr (he.trans_le ((div_le_one hR).mpr (Nat.cast_le.mpr hle)))
  rw [he] at hs
  have hp := div_pos hr' hR
  let Z := (z (inverseWidth R)).val
  have hz : 0 < Z := (z _).property
  have hc : Z ^ 2 * boxSum ν r / (R.val : ℝ)^3 ≤ L * ((r : ℝ)/R.val) ^ (3-p) := by
    calc
      _ = Z ^ 2 * (boxSum ν r / (r : ℝ)^3) * ((r : ℝ)/R.val)^3 := by field_simp
      _ ≤ L * ((r : ℝ)/R.val) ^ (-p) * ((r : ℝ)/R.val)^3 :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      _ = _ := by
        rw [sub_eq_add_neg, Real.rpow_add hp, Real.rpow_ofNat]
        ring
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hz)
  refine ((div_le_iff₀ (pow_pos hR 3)).mp hc).trans ?_
  refine (mul_le_mul_of_nonneg_left hu
    (mul_nonneg hL.le (Real.rpow_nonneg hp.le _))).trans_eq ?_
  unfold Z
  ring

/-- Every exponent strictly below the magnetic susceptibility degree
gives a single uniform comparison down to one lattice site. -/
theorem regular_of_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) {p : ℝ} (hp : 2 * Δ < p)
    (hp' : p < 3) : ∃ A : ℝ, 0 < A ∧ ∀ R : ℕ, Charge.Regular (boxSum ν) (3-p) A R := by
  obtain ⟨L,hL,hl⟩ := SmallWindow.box_density_bound hν hS h hp hp'
  obtain ⟨B,hB,hb⟩ := Mesh.Rotation.varianceUnit_le hν hS h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_inverseWidth.eventually (hl.and hb))
  let A := max (L*B^2) ((N.val : ℝ)^(3-p))
  have hA : 0 < A := lt_max_of_lt_left (by positivity)
  refine ⟨A,hA,?_⟩
  intro R r hr hrR
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hR : (0:ℝ) < R := Nat.cast_pos.mpr (by omega)
  by_cases hRN : N.val ≤ R
  · let R' : ℕ+ := ⟨R,by omega⟩
    obtain ⟨hs,hu⟩ := hN R' hRN
    have hc := relative (z := z) R' hL (lower_unit hν R' hu) hs r hr hrR
    exact hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (by positivity)) (Threshold.boxSum_pos hν R).le)
  · have hp₀ : (0:ℝ) < N.val := Nat.cast_pos.mpr N.pos
    have hRN' : (R : ℝ) ≤ N.val := Nat.cast_le.mpr (by omega)
    have hi : 1 ≤ (N.val : ℝ)^(3-p) * ((r : ℝ)/R)^(3-p) := by
      rw [← Real.mul_rpow hp₀.le (by positivity), ← mul_div_assoc]
      exact Real.one_le_rpow ((one_le_div hR).mpr
        (hRN'.trans (le_mul_of_one_le_right hp₀.le hr'))) (sub_nonneg.mpr hp'.le)
    exact (Threshold.boxSum_mono hν hrR).trans (le_mul_of_one_le_left
      (Threshold.boxSum_pos hν R).le (hi.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))))

theorem strict_regular (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ η L : ℝ, 0 < η ∧ 0 < L ∧ ∀ R, Charge.Regular (boxSum ν) (3/2+η) L R := by
  let η := 3/4 - Δ
  have hη : 0 < η := sub_pos.mpr h.upper
  obtain ⟨A,hA,hr⟩ := regular_of_limit hν hS h (p := 3/2-η)
    (by unfold η; linarith only [h.upper]) (by linarith only [hη])
  exact ⟨η,A,hη,hA,by rwa [show (3:ℝ)/2+η = 3-(3/2-η) by ring]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement
end

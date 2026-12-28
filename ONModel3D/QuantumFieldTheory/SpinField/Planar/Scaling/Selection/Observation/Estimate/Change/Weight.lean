module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Weight

/-! # A higher transfer power compensates for the short averaging radius -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

variable {m t M r s D q ε H Z T : ℝ}

/-- Common bound for a scalar before applying a derivative. -/
def intensity (m t M q : ℝ) : ℝ :=
  (m * t)⁻¹ ^ 3 * M ^ q

/-- The sixteenth wall power leaves twelve powers of length after
taking the divergence. The intermediate mirrors can be as far as T m. -/
def allowance (m t M q ε T : ℝ) : ℝ :=
  m ^ 12 * T ^ 15 * (t ^ ε * M ^ (q + 16))

theorem initial_weight (hm : 0 < m) (ht : 0 < t) (ht' : t ≤ 1)
    (hM : 1 ≤ M) (hT : 1 ≤ T) (hε : ε ≤ 1) (hH : 0 ≤ H)
    (hr : 0 ≤ r) (hr' : r ≤ D * (m * t * M))
    (hz : Z ≤ H * intensity m t M q / (m * t^8)) :
    r^16 * Z ≤ H * D^16 * allowance m t M q ε T := by
  have hM' := zero_lt_one.trans_le hM
  have ht₅ : t^5 ≤ t^ε := by
    rw [← Real.rpow_ofNat (n := 5)]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht' (by linarith only [hε])
  rw [allowance,Real.rpow_add hM',Real.rpow_ofNat]
  unfold intensity at hz
  refine (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ r^16)).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hr' 16) (by positivity)).trans ?_
  calc
    _ = H * D^16 * (m^12 * 1 * (t^5 * (M^q * M^16))) := by field_simp
    _ ≤ _ := by gcongr; exact one_le_pow₀ hT

private theorem ratio_weight (hm : 0 < m) (ht : 0 < t) (hM : 1 ≤ M)
    (hD : 1 ≤ D) (hT : 1 ≤ T) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hs : 0 < s) (hs' : s ≤ T * m)
    (hr : 0 ≤ r) (hr' : r ≤ D * (m * t * M)) :
    s^15 * (r/s)^(3+ε) ≤ (T*m)^15 * ((D*M)^16 * (t^3 * t^ε)) := by
  have hT' := zero_lt_one.trans_le hT
  have hM' := zero_lt_one.trans_le hM
  have hD' := zero_lt_one.trans_le hD
  have hs₁ : (s / (T*m))^15 ≤ (s / (T*m))^(3+ε) := by
    rw [← Real.rpow_ofNat (n := 15)]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity)
      ((div_le_one (by positivity)).mpr hs') (by linarith only [hε'])
  have hdm : (D*M)^(3+ε) ≤ (D*M)^16 := by
    rw [← Real.rpow_ofNat (n := 16)]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le hD hM)
      (by linarith only [hε'])
  rw [← div_le_iff₀' (by positivity : 0 < (T*m)^15), mul_div_right_comm, ← div_pow]
  refine (mul_le_mul_of_nonneg_right hs₁ (by positivity)).trans ?_
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  have hu : s / (T*m) * (r/s) ≤ D * M * t := by
    rw [div_mul_div_comm, mul_comm s, mul_div_mul_right _ _ hs.ne', div_le_iff₀ (by positivity)]
    exact hr'.trans ((le_mul_of_one_le_left (by positivity) hT).trans_eq (by ring))
  refine (Real.rpow_le_rpow (by positivity) hu (by positivity : 0 ≤ 3+ε)).trans ?_
  rw [Real.mul_rpow (by positivity) ht.le, Real.rpow_add ht,Real.rpow_ofNat]
  exact mul_le_mul_of_nonneg_right hdm (by positivity)

theorem mirror_weight (hm : 0 < m) (ht : 0 < t) (ht' : t ≤ 1) (hM : 1 ≤ M)
    (hD : 1 ≤ D) (hT : 1 ≤ T) (hε : 0 < ε) (hε' : ε ≤ 1) (hH : 0 ≤ H)
    (hs : 0 < s) (hs' : s ≤ T * m) (hr : 0 ≤ r) (hr' : r ≤ D * (m * t * M))
    (hz : Z ≤ H * intensity m t M q / s * (t^4 + (r/s)^(3+ε))) :
    s^16 * Z ≤ 2 * H * D^16 * allowance m t M q ε T := by
  have hM' := zero_lt_one.trans_le hM
  have ht₁ : t ≤ t^ε := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht ht' hε'
  have h₁ : s^15 * t^4 ≤ (T*m)^15 * ((D*M)^16 * (t^3 * t^ε)) := by
    apply mul_le_mul (pow_le_pow_left₀ hs.le hs' _) _ (by positivity) (by positivity)
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_left ht₁ (by positivity)).trans (le_mul_of_one_le_left
      (by positivity) (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hD hM)))
  have h₂ := ratio_weight hm ht hM hD hT hε hε' hs hs' hr hr'
  refine (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ s^16)).trans ?_
  rw [show s^16 * (H * intensity m t M q / s * (t^4 + (r/s)^(3+ε))) =
    H * intensity m t M q * (s^15 * t^4 + s^15 * (r/s)^(3+ε)) by field_simp]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (by unfold intensity; positivity : 0 ≤ H * intensity m t M q)).trans_eq ?_
  rw [allowance,Real.rpow_add hM',Real.rpow_ofNat]
  unfold intensity
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end

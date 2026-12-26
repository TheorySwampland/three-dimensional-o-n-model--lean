module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Definition

/-! The ordinary and double insertions at an auxiliary radius share
a single upper bound. Its normalization uses the actual outer charge.
The magnetic and charge exponents add up to the volume exponent three. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple

open NonGaussian
open Critical (pointDecayConstant pointDecayConstant_pos)

variable {ν : State} {C : ℝ} {i j l k : ℕ}

private theorem add_power (ρ : Slope) {x : ℝ} (hx : 0 < x) :
    x ^ (3 - ρ.val) * x ^ ρ.val = x ^ 3 := by
  rw [← Real.rpow_add hx, sub_add_cancel]
  norm_num

/-- Use the ordinary record at the inner scale to control a shorter
ordinary leg, before replacing its length by the separation parameter. -/
private theorem axial_price (ρ : Slope) (hν : IsFreeBoundaryState betaChi ν) (h : GoodAt ρ ν C i j)
    {s : ℕ} (hs : 0 < s) (hsi : s ≤ 2^i) :
    B ν (2^j) * Threshold.axial ν s * (s:ℝ)^ρ.val ≤
      A ν (2^j) * (pointDecayConstant * C) *
        (((2:ℝ)^i)^ρ.val * unit ν (2^i) (2^j)) := by
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hA : 0 < A ν (2^j) := A_pos hν (by positivity)
  have hB : 0 < B ν (2^j) := Qualification.amplitude_pos hν _
  have hR : 0 < (2:ℝ)^i := by positivity
  have ha := (Threshold.axial_upper hν hs).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.inner s hs hsi) pointDecayConstant_pos.le) (by positivity))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hB.le)
    (Real.rpow_nonneg hs'.le ρ.val)).trans_eq ?_
  rw [unit,mul_assoc (A ν (2^j)),mul_left_comm (A ν (2^j)),mul_left_comm (A ν (2^j)),
    mul_div_cancel₀ _ hA.ne']
  rw [A,Nat.cast_pow,Nat.cast_two,Real.div_rpow hs'.le hR.le]
  field_simp
  rw [← add_power ρ hs',← add_power ρ hR]
  ring

theorem price_at (ρ : Slope) (hν : IsFreeBoundaryState betaChi ν) (C : ℝ) (hC : 1 ≤ C)
    (L : ℕ) (hL : 0 < L) :
    ∃ P : ℝ, 0 < P ∧ ∀ {i j l k : ℕ}, GoodAt ρ ν C i j → 0 < l → k+2 ≤ i → l ≤ 8*L*2^k →
      let m := P * (((2:ℝ)^i)^ρ.val * unit ν (2^i) (2^j)) * (l:ℝ)^(-ρ.val)
      NearLeg.width ν ρ.val k ≤ m ∧ NearLeg.width ν ρ.val (k+2) ≤ m ∧
      B ν (2^j) * Threshold.axial ν (2^(k+2)) ≤ A ν (2^j) * m := by
  have hρ : 0 ≤ ρ.val := zero_le_one.trans ρ.property.1.le
  let M : ℝ := ↑(8*L : ℕ)
  have hM : 0 < M := by unfold M; positivity
  have hC' := zero_lt_one.trans_le hC
  have hp := pointDecayConstant_pos
  let Q := max C (pointDecayConstant*C)
  have hQ : 0 < Q := hC'.trans_le (le_max_left _ _)
  refine ⟨M^ρ.val * Q,by positivity,?_⟩
  intro i j l k h hl hk hm
  have hU : 0 < unit ν (2^i) (2^j) := unit_pos hν (by positivity) (by positivity)
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hr (n : ℕ) (hn : k ≤ n) : (l:ℝ) ≤ M * (2:ℝ)^n := by
    unfold M
    exact_mod_cast hm.trans
      (Nat.mul_le_mul_left (8*L) (Nat.pow_le_pow_right (by decide) hn))
  let W := ((2:ℝ)^i)^ρ.val * unit ν (2^i) (2^j)
  have hW : 0 < W := mul_pos (by positivity) hU
  have hw : NearLeg.budget ν ρ.val i ≤ Q * W := by
    rw [NearLeg.budget]
    unfold W
    rw [mul_left_comm Q]
    exact mul_le_mul_of_nonneg_left ((width_le_unit_at hν h).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hU.le)) (by positivity)
  have hw' (n : ℕ) (hn : k ≤ n) (hi : n ≤ i) :
      NearLeg.width ν ρ.val n ≤ M^ρ.val * Q * W * (l:ℝ)^(-ρ.val) := by
    rw [mul_assoc (M^_ : ℝ) Q]
    exact (NearLeg.width_le hν hρ hi hl (hr _ hn)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity))
        (by positivity))
  refine ⟨hw' k le_rfl (by omega),hw' (k+2) (by omega) hk,?_⟩
  let s : ℕ := 2^(k+2)
  have hs : 0 < s := by unfold s; positivity
  have hms : (l:ℝ) ≤ M * (s:ℝ) := by
    simpa only [s,Nat.cast_pow,Nat.cast_two] using hr (k+2) (by omega)
  have hd := Real.rpow_le_rpow hl'.le hms hρ
  rw [Real.mul_rpow hM.le (by positivity)] at hd
  have ha := axial_price ρ hν h hs (Nat.pow_le_pow_right (by decide) hk)
  have ha' : 0 ≤ B ν (2^j) * Threshold.axial ν s :=
    mul_nonneg (Qualification.amplitude_pos hν _).le (Threshold.axial_nonneg hν _)
  have hu : 0 < A ν (2^j) := A_pos hν (by positivity)
  rw [Real.rpow_neg hl'.le,← div_eq_mul_inv,← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ ≤ B ν (2^j) * Threshold.axial ν s * (M^ρ.val * (s:ℝ)^ρ.val) :=
      mul_le_mul_of_nonneg_left hd ha'
    _ = M^ρ.val * (B ν (2^j) * Threshold.axial ν s * (s:ℝ)^ρ.val) := by ring
    _ ≤ M^ρ.val * (A ν (2^j) * Q * W) := mul_le_mul_of_nonneg_left
      (ha.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hu.le) hW.le)) (by positivity)
    _ = _ := by unfold W; ring

theorem price (hν : IsFreeBoundaryState betaChi ν) (C : ℝ) (hC : 1 ≤ C)
    (L : ℕ) (hL : 0 < L) :
    ∃ P : ℝ, 0 < P ∧ ∀ {i j l k : ℕ}, Good ν C i j → 0 < l → k+2 ≤ i → l ≤ 8*L*2^k →
      let m := P * (((2:ℝ)^i)^(7/4:ℝ) * unit ν (2^i) (2^j)) * (l:ℝ)^(-(7/4:ℝ))
      NearLeg.width ν (7/4) k ≤ m ∧ NearLeg.width ν (7/4) (k+2) ≤ m ∧
      B ν (2^j) * Threshold.axial ν (2^(k+2)) ≤ A ν (2^j) * m := by
  obtain ⟨P,hP,h⟩ := price_at Slope.base hν C hC L hL
  exact ⟨P,hP,fun hg => h hg.at_base⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple

module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-! The fixed-multiple drop and the axial gain in
embedding/association/peak.md (5). At the outer endpoint the sliding
estimate gives the drop directly from the assumed axial lower bound.
The discrete secant comparison follows continuity/prediction.md (6). -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Cone

open MeasureTheory
open Critical (pointDecayConstant pointDecayConstant_pos slidingConstant slidingConstant_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {v B : ℕ} {a : ℝ}

theorem axial_multiple_upper (hν : IsFreeBoundaryState betaChi ν) (hv : 0 < v) (hB : 0 < B) :
    axial ν (B*v) ≤ (pointDecayConstant * slidingConstant / (B : ℝ)) *
      (boxSum ν v / (v : ℝ)^3) := by
  have hC := pointDecayConstant_pos
  have h := boxSum_scale hν hv (Nat.le_mul_of_pos_left v hB)
  refine (axial_upper hν (Nat.mul_pos hB hv)).trans ?_
  calc
    _ = (pointDecayConstant / (↑(B*v) : ℝ)) *
        (boxSum ν (B*v) / (↑(B*v) : ℝ)^2) := by ring
    _ ≤ (pointDecayConstant / (↑(B*v) : ℝ)) *
        (slidingConstant * (boxSum ν v / (v : ℝ)^2)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [Nat.cast_mul]; field_simp

theorem exists_half_drop (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < a) :
    ∃ B : ℕ, 0 < B ∧ ∀ v : ℕ, 0 < v → a * (boxSum ν v / (v : ℝ)^3) ≤ axial ν v →
      axial ν (B*v) ≤ axial ν v / 2 := by
  have hC := pointDecayConstant_pos
  have hS := slidingConstant_pos
  obtain ⟨B,hB⟩ := exists_nat_gt (2 * pointDecayConstant * slidingConstant / a)
  have hBp : 0 < (B : ℝ) := lt_trans (by positivity) hB
  refine ⟨B,Nat.cast_pos.mp hBp,?_⟩
  intro v hv h
  have h' : pointDecayConstant * slidingConstant / (B : ℝ) ≤ a / 2 := by
    rw [div_le_iff₀ hBp]
    linarith only [(div_lt_iff₀ ha).mp hB]
  refine (axial_multiple_upper hν hv (Nat.cast_pos.mp hBp)).trans ?_
  have hx := boxSum_pos hν v
  refine (mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ boxSum ν v / (v : ℝ)^3)).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h (by norm_num)

theorem axial_drop_antitone (hν : IsFreeBoundaryState betaChi ν) :
    Antitone fun n => axial ν n - axial ν (n+1) := by
  apply antitone_nat_of_succ_le
  intro n
  have h := axial_logConvex hν n 1
  have h' : 2 * axial ν (n+1) ≤ axial ν n + axial ν (n+2) := by
    apply le_of_sq_le_sq _ (add_nonneg (axial_nonneg hν _) (axial_nonneg hν _))
    nlinarith only [h,sq_nonneg (axial ν n - axial ν (n+2))]
  linarith only [h']

private theorem right_secant (hν : IsFreeBoundaryState betaChi ν) (v j : ℕ) :
    axial ν v - axial ν (v+j) ≤ (j : ℝ) * (axial ν v - axial ν (v+1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := axial_drop_antitone hν (Nat.le_add_right v j)
    rw [← Nat.add_assoc,Nat.cast_succ]
    linarith only [ih,h]

private theorem left_secant (hν : IsFreeBoundaryState betaChi ν) (i j : ℕ) :
    (j : ℝ) * (axial ν (i+j) - axial ν (i+j+1)) ≤ axial ν i - axial ν (i+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := axial_drop_antitone hν (Nat.le_succ (i+j))
    rw [← Nat.add_assoc,Nat.cast_succ]
    linarith only [ih,h,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) j)]

/-- The gain is uniform for all integer shifts towards the origin.
The estimate needs comparability only at the outer radius. -/
theorem exists_axial_gain (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ ∀ v : ℕ, 0 < v → a * (boxSum ν v / (v : ℝ)^3) ≤ axial ν v →
      ∀ k : ℕ, k ≤ v →
        b * ((k : ℝ) / v) * axial ν v ≤ axial ν (v-k) - axial ν v := by
  obtain ⟨B,hB,h⟩ := exists_half_drop hν ha
  refine ⟨1 / (2 * (B : ℝ)),by positivity,?_⟩
  intro v hv hlow k hk
  have hu := (axial_antitone hν (Nat.le_add_left (B*v) v)).trans (h v hv hlow)
  have hr := right_secant hν v (B*v)
  rw [Nat.cast_mul] at hr
  have hl := left_secant hν (v-k) k
  rw [Nat.sub_add_cancel hk] at hl
  refine le_trans ?_ hl
  rw [show 1 / (2 * (B : ℝ)) * ((k : ℝ) / v) * axial ν v =
    (k : ℝ) * (axial ν v / (2 * B * v)) by ring]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  linarith only [hr,hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Cone

module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label.Far
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Near

/-! Dyadic auxiliary lengths. The same envelope controls all shorter
mark distances, without any regularity hypothesis at the outer radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg

open MeasureTheory Qualification Long.Range

def width (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) (i : ℕ) :=
  dyadicWeight (amplitude ν) ρ i

def budget (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) (i : ℕ) :=
  ((2:ℝ)^i)^ρ * width ν ρ i

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ C : ℝ} {i j l : ℕ}

theorem width_pos (hν : IsFreeBoundaryState betaChi ν) (ρ : ℝ) (i : ℕ) :
    0 < width ν ρ i := weight_pos hν ρ i

theorem budget_pos (hν : IsFreeBoundaryState betaChi ν) (ρ : ℝ) (i : ℕ) :
    0 < budget ν ρ i := mul_pos (by positivity) (width_pos hν ρ i)

theorem budget_mono (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) :
    Monotone (budget ν ρ) := by
  intro i j h
  have he := dyadicWeight_scale (amplitude ν) ρ h
  rw [Real.div_rpow (by positivity) (by positivity),div_mul_eq_mul_div,
    le_div_iff₀' (by positivity)] at he
  exact he

theorem budget_floor (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) (i : ℕ) :
    amplitude ν 1 ≤ budget ν ρ i := by
  refine le_trans ?_ (budget_mono ν ρ (Nat.zero_le i))
  simpa only [budget,width,pow_zero,Real.one_rpow,one_mul] using
    self_le_dyadicWeight (amplitude ν) ρ 0

theorem budget_regular (h : Charge.Regular (amplitude ν) (-ρ) C (2^i)) :
    budget ν ρ i ≤ C * (((2:ℝ)^i)^ρ * amplitude ν (2^i)) := by
  have hi := (dyadicWeight_le_weight _ _ _).trans ((regular_iff_weight (by positivity)).mp h)
  exact (mul_le_mul_of_nonneg_left hi (show 0 ≤ ((2:ℝ)^i)^ρ by positivity)).trans_eq
    (mul_left_comm _ _ _)

theorem width_le (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hji : j ≤ i)
    (hl : 0 < l) (h : (l:ℝ) ≤ C * (2:ℝ)^j) :
    width ν ρ j ≤ C^ρ * budget ν ρ i * (l:ℝ)^(-ρ) := by
  have hc : 0 < C := pos_of_mul_pos_left
    ((Nat.cast_pos.mpr hl).trans_le h) (by positivity)
  rw [Real.rpow_neg (by positivity),← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have hw := width_pos hν ρ j
  calc
    _ ≤ width ν ρ j * (C * (2:ℝ)^j)^ρ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h hρ) hw.le
    _ = C^ρ * budget ν ρ j := by
      rw [budget,Real.mul_rpow hc.le (by positivity)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (budget_mono ν ρ hji) (by positivity)

theorem auxiliary_index {L : ℕ} (hL : 0 < L) (h : 4*L ≤ l) :
    ∃ j : ℕ, L * 2^(j+2) ≤ l ∧ l ≤ 8*L * 2^j := by
  let j := Nat.log 2 (l/(4*L))
  have hp : 0 < 4*L := by omega
  have hd : 0 < l/(4*L) := Nat.div_pos h hp
  have hl : 2^j ≤ l/(4*L) := Nat.pow_log_le_self 2 hd.ne'
  have hu : l/(4*L) < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨j,?_,?_⟩
  · rw [show L*2^(j+2) = 2^j * (4*L) by ring]
    exact (Nat.le_div_iff_mul_le hp).mp hl
  · exact ((Nat.div_lt_iff_lt_mul hp).mp hu).le.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg
end

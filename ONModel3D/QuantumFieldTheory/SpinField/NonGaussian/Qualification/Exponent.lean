module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Record
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Shell
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single smoothing exponent σ suffices for both directions at
every smaller ρ. In particular the reverse one-visit estimate need
only be supplied with the one fixed constant 2^σ, independently of
the input regularity constant in the magnetic comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification

open ArmLoss Budget Filter Long.Range MeasureTheory Threshold
open Critical (slidingConstant slidingConstant_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Site → ℝ} {p ρ σ C : ℝ}

/-- Maximize with the requested exponent. The witness is automatically
a record at every larger smoothing exponent, which is where the
reverse one-visit estimate can be used. -/
theorem weight_at_record (hν : IsFreeBoundaryState betaChi ν)
    (hP : Bridge.Arm.IsVisit betaChi P)
    (hs : Steps (dyadicLog (boxSum ν)) (visitLog ν P) (axialLog ν P))
    (hp : 0 < p) (hρ : 0 ≤ ρ) (hgap : 4 - 3 * p / 2 < ρ) (hσ : ρ ≤ σ)
    (hlower : ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in atTop,
      Charge.Regular (amplitude ν) (-σ) ((2 : ℝ)^σ) (2^i) →
        amplitude ν (2^i) ≤ B * P (site i)) :
    ∃ K : ℝ, 0 < K ∧ ∀ v, IsRecord (dyadicLog (boxSum ν)) p v →
      Long.Range.weight (amplitude ν) ρ (2^v) ≤ K * P (site v) := by
  obtain ⟨D, _, hD⟩ := visit_record hν hP.pos hs hp hgap
  obtain ⟨B, hB, hl⟩ := hlower
  obtain ⟨E, hE, he⟩ := uniform_bound (b := fun i => amplitude ν (2^i))
    (T := fun i => Charge.Regular (amplitude ν) (-σ) ((2 : ℝ)^σ) (2^i))
    (fun i => hP.pos (site i)) hB hl
  refine ⟨(2 : ℝ)^ρ * (E * (2 : ℝ)^D), by positivity, fun v hv => ?_⟩
  refine (weight_le_dyadicWeight (amplitude_pos hν) (amplitude_antitone hν) hρ v).trans ?_
  rw [mul_assoc ((2 : ℝ)^ρ) (E * (2 : ℝ)^D)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨i, hi, hr, hw⟩ := dyadicWeight_witness (amplitude_pos hν) ρ v
  have hl := he i (regular_of_record (amplitude_pos hν) (amplitude_antitone hν)
    (hρ.trans hσ) (hr.of_le (neg_le_neg hσ)))
  have hu := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (amplitude_pos hν _) hl
  rw [Real.logb_mul hE.ne' (hP.pos _).ne'] at hu
  change dyadicLog (amplitude ν) i ≤ Real.logb 2 E + pointLog P i at hu
  apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (weight_pos hν ρ v)
    (mul_pos (by positivity) (hP.pos _))).mp
  rw [hw, log_dyadic_term (amplitude_pos hν), Real.logb_mul (by positivity) (hP.pos _).ne',
    Real.logb_mul hE.ne' (by positivity), Real.logb_rpow (by norm_num) (by norm_num)]
  change _ ≤ Real.logb 2 E + D + pointLog P v
  linarith only [hu, hD v hv i hi]

/-- Equations (3) and (4) of `ratio/record.md` work with different
exponents for the target and the two visit comparisons. -/
theorem regular_of_wider (hν : IsFreeBoundaryState betaChi ν)
    (hP : Bridge.Arm.IsVisit betaChi P)
    (hs : Steps (dyadicLog (boxSum ν)) (visitLog ν P) (axialLog ν P))
    (hp : 0 < p) (hρ : 0 ≤ ρ) (hgap : 4 - 3 * p / 2 < ρ) (hσ : ρ ≤ σ)
    (hH : ∃ A : ℝ, 0 < A ∧ ∀ i v : ℕ, i ≤ v → Bridge.fourPoint ν 0 0 (site i) (site v) ≤
      A * boxDensity ν (2^v) * dyadicWeight (amplitude ν) σ i)
    (hlower : ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in atTop,
      Charge.Regular (amplitude ν) (-σ) ((2 : ℝ)^σ) (2^i) →
        amplitude ν (2^i) ≤ B * P (site i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ v in atTop, IsRecord (dyadicLog (boxSum ν)) p v →
      Charge.Regular (amplitude ν) (-ρ) C (2^v) := by
  obtain ⟨A, hA, h⟩ := hH
  have hupper := visit_upper hν hP hA h
  obtain ⟨C, hC, hc⟩ := regular_of_visit_bounds hν hP hs hp (hρ.trans hσ)
    (hgap.trans_le hσ) hupper hlower
  obtain ⟨K, hK, hk⟩ := weight_at_record hν hP hs hp hρ hgap hσ hlower
  obtain ⟨U, hU, hu⟩ := hupper
  refine ⟨K * (U * C), by positivity, ?_⟩
  filter_upwards [hc] with v hv hr
  rw [regular_iff_weight (by positivity), mul_assoc K, mul_assoc U]
  refine (hk v hr).trans (mul_le_mul_of_nonneg_left ((hu v).trans ?_) hK.le)
  exact mul_le_mul_of_nonneg_left ((dyadicWeight_le_weight ..).trans
    ((regular_iff_weight (by positivity)).mp (hv hr))) hU.le

/-- The magnetic density at a larger dyadic radius is controlled by
that at any smaller one, by the sliding bound. -/
theorem density_slide (hν : IsFreeBoundaryState betaChi ν) {i v : ℕ} (hi : i ≤ v) :
    boxDensity ν (2^v) ≤ slidingConstant * boxDensity ν (2^i) := by
  have h := boxSum_scale hν (m := 2^i) (n := 2^v) (by positivity)
    (Nat.pow_le_pow_right (by decide) hi)
  have hh : (2 : ℝ)^i ≤ (2 : ℝ)^v := pow_le_pow_right₀ (by norm_num) hi
  have hx := boxSum_pos hν (2^i)
  have hc := slidingConstant_pos
  simp only [boxDensity, Nat.cast_pow, Nat.cast_two] at h ⊢
  rw [pow_succ _ 2, pow_succ _ 2, ← div_div, ← div_div]
  rw [← mul_div_assoc]
  exact div_le_div₀ (by positivity) h (by positivity) hh

/-- The wider exponent provides a charge record at bounded distance.
Apply the magnetic comparison there with one fixed larger multiplier.
This removes the dependence of the reverse input on C. -/
theorem shell_of_wider (hν : IsFreeBoundaryState betaChi ν)
    (hP : Bridge.Arm.IsVisit betaChi P) (hρ : 0 ≤ ρ) (hσ : ρ < σ) (hσ' : σ < 3)
    (hH : ∃ A : ℝ, 0 < A ∧ ∀ i v : ℕ, i ≤ v → Bridge.fourPoint ν 0 0 (site i) (site v) ≤
      A * boxDensity ν (2^v) * dyadicWeight (amplitude ν) σ i)
    (hlower : ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in atTop,
      Charge.Regular (amplitude ν) (-σ) ((2 : ℝ)^σ) (2^i) →
        amplitude ν (2^i) ≤ B * P (site i)) (C : ℝ) :
    Shell (amplitude ν) (axial ν) (boxSum ν) ρ C := by
  by_cases hC : 1 ≤ C
  · have hpos := zero_lt_one.trans_le hC
    obtain ⟨L, hL⟩ := bounded_witness (amplitude_pos hν) (amplitude_antitone hν) hpos hρ hσ 0
    obtain ⟨K, hK, hk⟩ := magnetic_of_bounds hν hP (hρ.trans hσ.le) hσ' hH hlower (2^L)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hk
    have hc := slidingConstant_pos
    refine ⟨slidingConstant * K, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (N + L)] with v hv hr
    obtain ⟨i, hi, hiL, hrec, _, _⟩ := hL v hr v le_rfl le_rfl
    have hl := hN i (by omega) (regular_of_record (amplitude_pos hν) (amplitude_antitone hν)
      (hρ.trans hσ.le) hrec)
    have hd : boxDensity ν (2^i) ≤ K * axial ν (2^v) := by
      rw [boxDensity, Nat.cast_pow, Nat.cast_two, div_le_iff₀ (by positivity)]
      refine hl.trans ?_
      rw [mul_right_comm K (axial ν (2^v)) (((2 : ℝ)^i)^3)]
      exact mul_le_mul_of_nonneg_left (axial_antitone hν
        (by rw [← pow_add, add_comm]; exact Nat.pow_le_pow_right (by decide) hiL)) (by positivity)
    have hu := (density_slide hν hi).trans (mul_le_mul_of_nonneg_left hd hc.le)
    rw [boxDensity, Nat.cast_pow, Nat.cast_two, div_le_iff₀ (by positivity)] at hu
    exact hu.trans_eq (by ring)
  · exact ⟨1, zero_lt_one, Eventually.of_forall fun _ hv =>
      (hC (one_le_constant hν hv)).elim⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification

module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Drop.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower.Power

/-! Qualification from the two local estimates in `residence-power.md`.
The magnetic drop is uniform at all radii. For the reverse comparison
one may choose the distant window first, then a single escaping sequence
and a single order of separated moments. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification

open ArmLoss Budget Filter Long.Range MeasureTheory Threshold
open ResidencePower (Remote CubicBound SeparatedBound)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Site → ℝ} {ρ σ C : ℝ}

/-- Remove the drop hypothesis from the cubic-moment criterion. The
cubic estimate is needed for arbitrarily large fixed multipliers,
with no uniformity in the multiplier or in the remote sequence. -/
theorem reverse_of_residence (hν : IsFreeBoundaryState betaChi ν)
    (hP : Bridge.Arm.IsVisit betaChi P) (hC : 1 ≤ C)
    (h₃ : ∃ᶠ B : ℕ in atTop, ∃ b, Remote ν b ∧ CubicBound ν b B σ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop, Charge.Regular (amplitude ν) (-σ) C (2^i) →
      amplitude ν (2^i) ≤ K * P (site i) := by
  obtain ⟨D, _, hd⟩ := residence_drop hν
  obtain ⟨B, hB, b, hb, hc⟩ := frequently_atTop.mp h₃ D
  refine ResidencePower.reverse_of_cubic hν hP hb hC ?_ hc
  exact Eventually.of_forall fun i _ =>
    (mul_le_mul_of_nonneg_left (axial_antitone hν (Nat.mul_le_mul_right _ hB))
      (by norm_num : (0 : ℝ) ≤ 8)).trans (hd i)

theorem reverse_of_marks (hν : IsFreeBoundaryState betaChi ν)
    (hP : Bridge.Arm.IsVisit betaChi P) (hC : 1 ≤ C)
    (hmark : ∃ᶠ B : ℕ in atTop, ∃ b, ∃ m : ℕ, Remote ν b ∧ 3 ≤ m ∧
      3 < (3-σ) * (m : ℝ) ∧ SeparatedBound ν b B m σ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop, Charge.Regular (amplitude ν) (-σ) C (2^i) →
      amplitude ν (2^i) ≤ K * P (site i) := by
  apply reverse_of_residence hν hP hC
  refine hmark.mono fun B h => ?_
  obtain ⟨b, m, hb, hm, hg, hs⟩ := h
  exact ⟨b, hb, ResidencePower.cubic_of_separated hν hm hg hs⟩

/-- Both deductions use the same exponent σ and the same charge
constant 2^σ in the separated-moment estimate. Only the direction
from ordinary records to charge regularity uses the arm steps. -/
theorem of_separated (hν : IsFreeBoundaryState betaChi ν)
    (hP : Bridge.Arm.IsVisit betaChi P) (hρ : 0 ≤ ρ) (hσ : ρ < σ) (hσ' : σ < 3)
    (hH : ∃ A : ℝ, 0 < A ∧ ∀ i v : ℕ, i ≤ v → Bridge.fourPoint ν 0 0 (site i) (site v) ≤
      A * boxDensity ν (2^v) * dyadicWeight (amplitude ν) σ i)
    (hmark : ∃ᶠ B : ℕ in atTop, ∃ b, ∃ m : ℕ, Remote ν b ∧ 3 ≤ m ∧
      3 < (3-σ) * (m : ℝ) ∧ SeparatedBound ν b B m σ ((2 : ℝ)^σ)) :
    (∀ C : ℝ, Shell (amplitude ν) (axial ν) (boxSum ν) ρ C) ∧
      (Steps (dyadicLog (boxSum ν)) (visitLog ν P) (axialLog ν P) →
        ∀ p : ℝ, 0 < p → 4 - 3*p/2 < ρ →
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ v in atTop, IsRecord (dyadicLog (boxSum ν)) p v →
          Charge.Regular (amplitude ν) (-ρ) C (2^v)) := by
  have hl := reverse_of_marks hν hP (Real.one_le_rpow (by norm_num) (hρ.trans hσ.le)) hmark
  exact ⟨shell_of_wider hν hP hρ hσ hσ' hH hl,
    fun hs _ hp hgap => regular_of_wider hν hP hs hp hρ hgap hσ.le hH hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification

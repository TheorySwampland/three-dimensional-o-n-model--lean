module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Near
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Witness

/-! Magnetic records imply charge regularity once the two one-visit
comparisons are available. No record comparison at any pair of
intermediate magnetic radii is assumed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification

open ArmLoss Budget Filter Long.Range MeasureTheory Threshold

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Site → ℝ} {p ρ : ℝ}

/-- The charge estimate of `ratio/record.md` (2). The visit upper
bound and the reverse estimate on charge records enter separately.
The latter is needed for just the fixed constant 2^ρ. -/
theorem regular_of_visit_bounds (hν : IsFreeBoundaryState betaChi ν)
    (hP : Bridge.Arm.IsVisit betaChi P)
    (hs : Steps (dyadicLog (boxSum ν)) (visitLog ν P) (axialLog ν P))
    (hp : 0 < p) (hρ : 0 ≤ ρ) (hgap : 4 - 3 * p / 2 < ρ)
    (hupper : ∃ A : ℝ, 0 < A ∧ ∀ i, P (site i) ≤ A * dyadicWeight (amplitude ν) ρ i)
    (hlower : ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in atTop,
      Charge.Regular (amplitude ν) (-ρ) ((2 : ℝ)^ρ) (2^i) →
        amplitude ν (2^i) ≤ B * P (site i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ v in atTop, IsRecord (dyadicLog (boxSum ν)) p v →
      Charge.Regular (amplitude ν) (-ρ) C (2^v) := by
  obtain ⟨δ, hd, hδ⟩ := exists_between hgap
  obtain ⟨D, _, hD⟩ := visit_record hν hP.pos hs hp hd
  obtain ⟨A, hA, hu⟩ := hupper
  obtain ⟨B, hB, hl⟩ := hlower
  have ha (i : ℕ) : 0 < P (site i) := hP.pos _
  obtain ⟨E, hE, he⟩ := uniform_bound (b := fun i => amplitude ν (2^i))
    (T := fun i => Charge.Regular (amplitude ν) (-ρ) ((2 : ℝ)^ρ) (2^i)) ha hB hl
  obtain ⟨L, hL⟩ := close_witness (T := IsRecord (dyadicLog (boxSum ν)) p) (D := D)
    ha (amplitude_pos hν) (amplitude_antitone hν) hρ hδ hA hE hu he hD
  obtain ⟨C, hC, hc⟩ := regular_of_close (amplitude_pos hν) (amplitude_antitone hν)
    (amplitude_logConvex hν) hρ L
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_gt_atTop L] with v hv hr
  obtain ⟨i, hi, hiL, hrec, hw⟩ := hL v hr
  exact hc v hv i hi hiL hrec hw

theorem regular_of_bounds (hν : IsFreeBoundaryState betaChi ν)
    (hP : Bridge.Arm.IsVisit betaChi P)
    (hs : Steps (dyadicLog (boxSum ν)) (visitLog ν P) (axialLog ν P))
    (hp : 0 < p) (hρ : 0 ≤ ρ) (hgap : 4 - 3 * p / 2 < ρ)
    (hH : ∃ A : ℝ, 0 < A ∧ ∀ i v : ℕ, i ≤ v → Bridge.fourPoint ν 0 0 (site i) (site v) ≤
      A * boxDensity ν (2^v) * dyadicWeight (amplitude ν) ρ i)
    (hlower : ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in atTop,
      Charge.Regular (amplitude ν) (-ρ) ((2 : ℝ)^ρ) (2^i) →
        amplitude ν (2^i) ≤ B * P (site i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ v in atTop, IsRecord (dyadicLog (boxSum ν)) p v →
      Charge.Regular (amplitude ν) (-ρ) C (2^v) := by
  obtain ⟨A, hA, h⟩ := hH
  exact regular_of_visit_bounds hν hP hs hp hρ hgap (visit_upper hν hP hA h) hlower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification

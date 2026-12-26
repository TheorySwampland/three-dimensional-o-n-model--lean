module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Visit
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Witness

/-! The visit loss at a mass record has slope strictly below the
charge tilt. The maximizing charge scale therefore lies a bounded
number of steps back. Log convexity controls the remaining steps. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History

open NonGaussian Budget Threshold Qualification Long.Range Filter

theorem regular {ν : State} {p ρ : ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (hp : 1 < p) (hρ : 0 ≤ ρ) (hr : ρ < 3) (hgap : 4 - p < ρ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j, IsRecord (mass ν) p j →
      Charge.Regular (amplitude ν) (-ρ) C (2^j) := by
  obtain ⟨P,hP⟩ := Bridge.Arm.exists_visit
  obtain ⟨A,hA,hu⟩ := forward hν hP hρ hr
  obtain ⟨B,hB,hl⟩ := reverse hν hP hρ hr
  obtain ⟨D,_,hd⟩ := arm hν hP hp
  have ha (i : ℕ) : 0 < P (site i) := hP.pos _
  obtain ⟨L,hL⟩ := close_witness (T := IsRecord (mass ν) p) (D := D)
    ha (amplitude_pos hν) (amplitude_antitone hν) hρ hgap hA hB hu hl hd
  obtain ⟨C,hC,hc⟩ := regular_of_close (amplitude_pos hν) (amplitude_antitone hν)
    (amplitude_logConvex hν) hρ L
  have he : ∀ᶠ j : ℕ in atTop, IsRecord (mass ν) p j →
      Long.Range.weight (amplitude ν) ρ (2^j) ≤ C * amplitude ν (2^j) := by
    filter_upwards [eventually_gt_atTop L] with j hj hrec
    obtain ⟨i,hi,hdist,hi',hw⟩ := hL j hrec
    exact (regular_iff_weight (by positivity)).mp (hc j hj i hi hdist hi' hw)
  have hpos (j : ℕ) := amplitude_pos hν (2^j)
  obtain ⟨K,_,hk⟩ := uniform_bound (T := IsRecord (mass ν) p)
    (b := fun j => Long.Range.weight (amplitude ν) ρ (2^j)) hpos hC he
  refine ⟨max 1 K,le_max_left ..,fun j hj => (regular_iff_weight (by positivity)).mpr ?_⟩
  exact (hk j hj).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (hpos j).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History

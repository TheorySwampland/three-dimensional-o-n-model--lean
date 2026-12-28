module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Interior
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Axis

/-! The panel mean at a single qualifying radius. Positivity of
the free critical two-point function covers the finitely many radii
below the threshold in the axial comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Chart

open MeasureTheory NonGaussian Threshold Twist.Row
open Critical (slidingConstant slidingConstant_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p C : ℝ}

theorem magnetic (hν : IsFreeBoundaryState betaChi ν) (hp : 1 ≤ p) (hC : 0 < C) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ r : ℕ, 1 ≤ r → Charge.Regular (boxSum ν) p C r →
      ∀ x ∈ box (L*r), c * boxDensity ν r ≤ twoPoint ν x := by
  obtain ⟨N, c, _, hc, h⟩ := Scaling.Record.Axis.restricted_multiple (3*L) hp hC
  have hg := axial_pos hν (3*L*N)
  have hx := boxSum_pos hν N
  refine ⟨min c (axial ν (3*L*N) / boxSum ν N), by positivity, ?_⟩
  intro r hr hR x hmem
  have he := Charge.twoPoint_axis_le hν (Charge.Cube.l1_le hmem)
  rw [← Nat.mul_assoc] at he
  refine le_trans ?_ he
  have hd := boxDensity_pos hν hr
  rcases le_total N r with hNr | hrN
  · exact (mul_le_mul_of_nonneg_right (min_le_left ..) hd.le).trans
      (h (Qualification.regular hν) hNr hR)
  have ht : boxDensity ν r ≤ boxSum ν N :=
    (div_le_self (boxSum_pos hν _).le (one_le_pow₀ (Nat.one_le_cast.mpr hr))).trans
      (boxSum_mono hν hrN)
  exact (mul_le_mul (min_le_right ..) ht hd.le (div_pos hg hx).le).trans
    ((div_mul_cancel₀ _ hx.ne').le.trans (axial_antitone hν (Nat.mul_le_mul_left _ hrN)))

theorem mean (hν : IsFreeBoundaryState betaChi ν) (hp : 1 ≤ p) (hC : 0 < C) :
    ∃ d > (0 : ℝ), ∀ k : ℕ, Charge.Regular (boxSum ν) p C (2^k) → Retain.Mean ν d k := by
  obtain ⟨c, hc, hm⟩ := magnetic hν hp hC 32
  have hs := slidingConstant_pos
  refine ⟨(c/2)/(8 * slidingConstant * (↑(32:ℕ):ℝ)^2), by positivity, ?_⟩
  intro k hr I E _ _ _ g q loc T h a z hz
  refine h.bound hν (half_pos hc) hz ?_ a
  intro w hw
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right
    (hm _ (one_le_pow₀ one_le_two) hr _ (h.span z hz w hw)) zero_le_two).trans
      (h.lower z hz w hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Chart

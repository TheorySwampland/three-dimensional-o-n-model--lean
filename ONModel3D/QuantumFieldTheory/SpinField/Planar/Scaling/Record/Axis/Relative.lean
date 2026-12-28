module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Restrict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Box

/-! At the free critical point the axial correlation is positive at
every finite radius. Restore the finitely many radii below the
uniform threshold and recover the two powers of the axial ratio. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open MeasureTheory NonGaussian Threshold
open Critical (pointDecayConstant pointDecayConstant_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p q A B : ℝ}

theorem density_upper (hν : IsFreeBoundaryState betaChi ν) {r R : ℕ}
    (hr : 1 ≤ r) (hrR : r ≤ R) :
    boxDensity ν R ≤ Critical.slidingConstant * ((r : ℝ)/R) * boxDensity ν r := by
  have h := density_of_ratio (Qualification.regular hν) (hr.trans hrR) hr (p := 2)
    (C := Critical.slidingConstant) (by rw [Real.rpow_two]; exact quadratic hν hr hrR)
  simpa only [show (3-2 : ℝ) = 1 by norm_num,Real.rpow_one] using h

theorem density_lower (hν : IsFreeBoundaryState betaChi ν) (hp : 1 ≤ p) (hA : 0 < A)
    (he : ∀ R : ℕ, Charge.Regular (boxSum ν) p A R) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 1 ≤ r → c * boxDensity ν r ≤ axial ν (L*r) := by
  obtain ⟨N,c,_,hc,hl⟩ := restricted_multiple L hp hA
  have hg := axial_pos hν (L*N)
  have hx := boxSum_pos hν N
  refine ⟨min c (axial ν (L*N) / boxSum ν N),by positivity,fun r hr => ?_⟩
  have hd := boxDensity_pos hν hr
  rcases le_total N r with h|h
  · exact (mul_le_mul_of_nonneg_right (min_le_left ..) hd.le).trans
      (hl (Qualification.regular hν) h (he r))
  · have ht : boxDensity ν r ≤ boxSum ν N :=
      (div_le_self (boxSum_pos hν _).le (one_le_pow₀ (Nat.one_le_cast.mpr hr))).trans
        (boxSum_mono hν h)
    exact (mul_le_mul (min_le_right ..) ht hd.le (div_pos hg hx).le).trans
      ((div_mul_cancel₀ _ hx.ne').le.trans (axial_antitone hν (Nat.mul_le_mul_left L h)))

/-- The two box powers p,q correspond to axial powers 3-q,3-p.
The constants apply simultaneously to every pair of radii. -/
theorem axial_powers (hν : IsFreeBoundaryState betaChi ν) (hp : 1 ≤ p)
    (hA : 0 < A) (hB : 0 < B)
    (hl : ∀ R : ℕ, Charge.Regular (boxSum ν) p A R)
    (hu : ∀ r R : ℕ, 1 ≤ r → r ≤ R →
      boxSum ν R / boxSum ν r ≤ B * ((R : ℝ)/r)^q) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r R : ℕ, 1 ≤ r → r ≤ R →
      c * ((R : ℝ)/r)^(3-q) * axial ν R ≤ axial ν r ∧
      axial ν r ≤ C * ((R : ℝ)/r)^(3-p) * axial ν R := by
  obtain ⟨d,hd,h⟩ := density_lower hν hp hA hl 1
  simp only [one_mul] at h
  have hs := pointDecayConstant_pos
  have hv := Qualification.regular hν
  refine ⟨(pointDecayConstant * B / d)⁻¹,pointDecayConstant * A / d,
    by positivity,by positivity,fun r R hr hrR => ?_⟩
  have hR := hr.trans hrR
  refine ⟨?_,axial_of_ratio hv hr hR hA hd (h R hR)
    ((div_le_iff₀ (boxSum_pos hν R)).mpr (hl R r hr hrR))⟩
  have ht := axial_of_ratio hv hR hr hB hd (h r hr) (hu r R hr hrR)
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  rw [show (r : ℝ)/R = ((R : ℝ)/r)⁻¹ by rw [inv_div],
    Real.inv_rpow (by positivity),mul_right_comm,← div_eq_mul_inv,
    le_div_iff₀ (by positivity)] at ht
  rw [mul_assoc,inv_mul_le_iff₀ (by positivity),mul_comm (((R : ℝ)/r)^(3-q))]
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

module

public import ONModel3D.StatisticalMechanics.Cylinder.Vacuum.Strict

/-! The Hilbert operator norm is the positive vacuum value of the
continuous transfer and dominates every eigenvalue in absolute value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum

open MeasureTheory
open FixedCenter.Large
open scoped InnerProductSpace ComplexConjugate

variable {N L : ℕ+} {β r : ℝ}

def lead (N L : ℕ+) (β : ℝ) : ℝ := ‖T N L β‖

theorem lead_pos (N L : ℕ+) (β : ℝ) : 0 < lead N L β := norm_T_pos N L β

theorem abs_le_lead {f : Wave N L} (hf : f ≠ 0) (he : IsEigenfunction β r f) :
    |r| ≤ lead N L β := by
  simpa only [lead, Complex.norm_real, Real.norm_eq_abs] using norm_eigen_le hf (eigen_iff.mp he)

theorem positive_lead (N L : ℕ+) (β : ℝ) : ∃ f : Wave N L,
    (∀ s, 0 < (f s).re ∧ (f s).im = 0) ∧ IsEigenfunction β (lead N L β) f := by
  obtain ⟨z,f,hz,hf,he⟩ := attains N L β
  exact ⟨magnitude f, fun s => ⟨norm_pos_iff.mpr (nonvanishing hz he hf s),rfl⟩,
    magnitude_eigen hz he⟩

theorem wave_ne_zero {f : Wave N L} (hp : ∀ s, 0 < (f s).re ∧ (f s).im = 0) :
    f ≠ 0 := by
  intro hf
  obtain ⟨s⟩ := nonempty N L
  exact (hp s).1.ne (by simp [hf])

theorem vacuum (N L : ℕ+) (β : ℝ) : IsVacuumValue N L β (lead N L β) := by
  obtain ⟨f,hp,he⟩ := positive_lead N L β
  refine ⟨lead_pos N L β,⟨f,wave_ne_zero hp,he⟩,?_⟩
  rintro r ⟨g,hg,hr⟩
  exact (le_abs_self r).trans (abs_le_lead hg hr)

theorem exists_value (N L : ℕ+) (β : ℝ) : ∃ r, IsVacuumValue N L β r :=
  ⟨lead N L β,vacuum N L β⟩

theorem lead_eq (h : IsVacuumValue N L β r) : lead N L β = r :=
  (vacuum N L β).2.unique h.2

theorem positive (h : IsVacuumValue N L β r) :
    ∃ f : Wave N L, (∀ s, 0 < (f s).re ∧ (f s).im = 0) ∧ IsEigenfunction β r f := by
  rw [← lead_eq h]
  exact positive_lead N L β

theorem abs_le (h : IsVacuumValue N L β r) {u : ℝ} {f : Wave N L}
    (hf : f ≠ 0) (he : IsEigenfunction β u f) : |u| ≤ r :=
  (abs_le_lead hf he).trans_eq (lead_eq h)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum
end

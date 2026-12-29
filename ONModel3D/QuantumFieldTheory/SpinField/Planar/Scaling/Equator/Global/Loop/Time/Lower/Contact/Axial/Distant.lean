module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Word.Distant

/-! A common distance prepares both normalized endpoints on the left of the reflection line. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Axial

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Light.Plane (Discrete family)
open Light.Ultra (sections)
open Recovery.Plane.Cone
open Recovery.Plane.Sheet.Mirror

theorem prepared {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} (ht : Tendsto t U atTop) {m : ℕ → ℤ} {D : ℝ}
    (hm : ∀ᶠ i in U, |(m i : ℝ)| ≤ D * Real.exp (t i))
    {ξ η : sections (family ν)} (hξ : Discrete hν t ξ) (hη : Discrete hν t η) :
    ∃ C E R : ℝ, 0 < C ∧ 0 < E ∧
      ∀ (p q : ℕ → ℕ), Ray.Beyond U t R p → Ray.Beyond U t R q → ∀ᶠ i in U,
        Word.Prepared hν false (0 : Fin 2).succ (m i)
          ((C : ℂ)⁻¹ • (Position.travel hν 0 false p ξ).val i) ∧
        Word.Prepared hν false (0 : Fin 2).succ (m i)
          ((E : ℂ)⁻¹ • (Position.travel hν 0 false q η).val i) := by
  obtain ⟨C, R₁, hC, hp⟩ := Word.distant ht 0 false hm hξ
  obtain ⟨E, R₂, hE, hq⟩ := Word.distant ht 0 false hm hη
  have haxis : (0 : Fin 2).succ ≠ 0 := Fin.succ_ne_zero _
  refine ⟨C, E, max R₁ R₂, hC, hE, fun p q hp' hq' => ?_⟩
  filter_upwards [hp p (Word.nearer (le_max_left _ _) hp'),
    hq q (Word.nearer (le_max_right _ _) hq')] with i hi hj
  have h := Assembly.tested_one hν false haxis (m i)
  exact ⟨Word.prepare haxis h hi, Word.prepare haxis h hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Axial
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Selection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Criterion

/-! The upper and lower estimates refer to the same heated dipole pair.
The selected law gives mixed-moment convergence before changing probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness

open Critical NonGaussian Filter MeasureTheory Thermal
open Thermal.Infrared (Dipole covariance)
open scoped Topology

/-- The infrared argument chooses the test pair. The one-sided budget is
valid for each allowed pair. The regularity and support restrictions on
the test pair are the same in the two statements. -/
structure HeatedTests (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (allowed : FieldLaw 2 → (ℝ → ℝ) → Dipole → Dipole → Prop) : Prop where
  infrared : ∀ (u : ℕ → ℕ) (Q P : FieldLaw 2), HeatedLimit ν S p (Thermal.Unit.T ν) 1 u Q P →
      Tendsto (fun i => rate betaChi (Thermal.Unit.T ν) m (u i) 1) atTop (𝓝 0) →
      ∃ (G : ℝ → ℝ) (H A : Dipole), allowed P G H A ∧
        ∃ (α : ℝ) (d : ℝ → ℝ) (wall : ℝ → ℝ → ℝ), Infrared.Line α d wall (covariance P G H A)
  budget : ∀ (u : ℕ → ℕ) (Q P : FieldLaw 2), HeatedLimit ν S p (Thermal.Unit.T ν) 1 u Q P →
      Tendsto (fun i => rate betaChi (Thermal.Unit.T ν) m (u i) 1) atTop (𝓝 0) →
      ∀ (G : ℝ → ℝ) (H A : Dipole), allowed P G H A →
        ∀ r > (0 : ℝ), Heat.Control (covariance P G H A r)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {r : FieldLaw 2 → ℕ} {D : FieldLaw 2 → Set ℝ}
    {allowed : FieldLaw 2 → (ℝ → ℝ) → Dipole → Dipole → Prop}

theorem select_of_tests (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ht : ThermalTests ν S p D) (hc : ChartTests ν S p D r)
    (hh : HeatedTests ν S p allowed) :
    ∃ P, HasFieldLimit atBot (law ν S (probeUnit ν S p)) P ∧ clusterLaws ν S p = {P} := by
  have hT := Thermal.Unit.tendsto_T hν hS hp ht.scaling
  exact select_of_mass hν hS hp ht hc
    (positive_of_probe hν hS hp hT allowed hh.infrared hh.budget)

/-- The observations need only be controlled in one fixed probe unit.
All nonzero real probes then select a single law in their own units. -/
theorem singleton_of_tests (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ht : ThermalTests ν S p D) (hc : ChartTests ν S p D r)
    (hh : HeatedTests ν S p allowed) (q : RealTest) (hq : q ≠ 0) :
    ∃ μ : FieldLaw 2, clusterLaws ν S q = {μ} := by
  obtain ⟨P, _, hP⟩ := select_of_tests hν hS hp ht hc hh
  have hf := (full_limit_iff ν S hν hS p hp).2.2.2.1.mpr ⟨P, hP⟩
  exact (full_limit_iff ν S hν hS q hq).2.2.2.1.mp hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness

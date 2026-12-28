module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Positive.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Dipole

/-! The mass contradiction for the common heated dipole covariance.
Each heated limit may use its own test pair and two-point function. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Critical Filter MeasureTheory NonGaussian
open Infrared (Dipole covariance)
open scoped Topology

/-- The moving infrared line and the one-sided heat bounds cannot hold
for the same family of dipole measurements. -/
theorem Infrared.Line.not_heat {α : ℝ} {d : ℝ → ℝ} {wall cov : ℝ → ℝ → ℝ}
    (hl : Infrared.Line α d wall cov) : ¬ ∀ r > (0 : ℝ), Heat.Control (cov r) := by
  intro hh
  have hlo : DyadicLower cov := hl.eventually_lower
  exact hlo.not_upper fun r hr R hR => Heat.dyadic_upper hr hR (hh r hr)

/-- The infrared input selects an admissible test on the particular heated
limit. The heat input applies to that very test. The predicate `allowed`
can encode the support geometry and the normalization of `G`. -/
theorem positive_of_probe {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hT : Tendsto T atTop atTop)
    (allowed : FieldLaw 2 → (ℝ → ℝ) → Dipole → Dipole → Prop)
    (hlower : ∀ (u : ℕ → ℕ) (Q P : FieldLaw 2), HeatedLimit ν S p T 1 u Q P →
      Tendsto (fun i => rate betaChi T m (u i) 1) atTop (𝓝 0) →
      ∃ (G : ℝ → ℝ) (H A : Dipole), allowed P G H A ∧
        ∃ (α : ℝ) (d : ℝ → ℝ) (wall : ℝ → ℝ → ℝ), Infrared.Line α d wall (covariance P G H A))
    (hupper : ∀ (u : ℕ → ℕ) (Q P : FieldLaw 2), HeatedLimit ν S p T 1 u Q P →
      Tendsto (fun i => rate betaChi T m (u i) 1) atTop (𝓝 0) →
      ∀ (G : ℝ → ℝ) (H A : Dipole), allowed P G H A →
        ∀ r > (0 : ℝ), Heat.Control (covariance P G H A r)) :
    Positive betaChi T m := by
  by_contra hneg
  obtain ⟨u, Q, P, hlim, hz⟩ := exists_heated_of_not_positive hν hS hp hT hneg
  obtain ⟨G, H, A, hadm, α, d, wall, hl⟩ := hlower u Q P hlim hz
  exact hl.not_heat (hupper u Q P hlim hz G H A hadm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

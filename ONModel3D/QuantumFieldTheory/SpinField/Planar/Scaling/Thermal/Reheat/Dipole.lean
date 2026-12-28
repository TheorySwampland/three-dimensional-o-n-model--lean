module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Aperture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.LocalOrder

/-! Microscopic angular tests at fixed angles and local dipole probes
on the original heated rows. Both measurements use the same limiting
field and the same critical unit. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Equator.Window (Secant table arm)
open scoped Topology

/-- Only fixed-aperture limits on normalized thermal laws are needed.
The two labels of the angular average may be coupled. -/
def AngularTests (S : LatticeFamily) (f : ℕ → FieldLaw 2 → ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (_ : IsProbabilityMeasure ρ)
    (x y : Ω → ℝ) (R z a B : ℝ) (M : ℝ → ℝ × ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ)
    (U : ℝ → ℕ → ℝ → ℝ),
    Measurable x ∧ (∀ᵐ w ∂ρ, |x w| ≤ R ∧ |y w| ≤ R) ∧ 0 < a ∧
    (∀ β ∈ Set.Icc (betaChi / 2) betaChi, Secant (M β) (g β) z a B) ∧
    (∃ᶠ k in atTop, ∃ F, Reading S (fun β => table (M β) z k) F) ∧
    (∀ᶠ k in atTop, ∀ᶠ t in atTop, ∀ β ∈ Set.Icc (betaChi / 2) betaChi,
      Real.exp t * m β ≤ 1 →
      let v := fun w => U β k (t + x w) + U β k (t + y w)
      Integrable v ρ ∧ g β (arm k) t = ∫ w, v w ∂ρ) ∧
    ∀ᶠ k in atTop, Reading S (fun β => U β k) (f k)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {u : ℕ → ℕ} {Q P : FieldLaw 2} {η c C : ℝ} {f : ℕ → FieldLaw 2 → ℝ}

theorem Measurements.of_dipoles (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P)
    (hT : Tendsto (Unit.T ν) atTop atTop)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0))
    (ho : Orbit P (profile P) η) (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (ht : AngularTests S f) (hs : ChannelTests (h.lattice hS) P η)
    (hf : ∃ d > (0 : ℝ), 3/2 - η ≤ 2*d ∧
      Heat.DipoleTests h hν hS hp hT zero_lt_one ho.strict.relative d) :
    Measurements ν u (h.lattice hS) P f η := by
  obtain ⟨Ω, mΩ, ρ, hρ, x, y, R, z, a, B, M, g, U, hx, hy, ha, hsec, hM, hA, hU⟩ := ht
  obtain ⟨d, hd, hle, htest⟩ := hf
  exact of_local hν hS hp h hT hz ho (Contact.of_readings hS h hT zero_le_one hz
    (axis_limit hν hS hp h hT zero_le_one) ho hg hc hC hx hy ha hsec hM hA hU)
    ⟨d, hd, hle, htest.fixedOrder⟩ hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

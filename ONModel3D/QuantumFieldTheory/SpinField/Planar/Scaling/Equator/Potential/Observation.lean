module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Aperture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Radius

/-! Reduce the simultaneous angular and pressure estimates to physical
one-coordinate variation, integrated costs and the local radial limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

open Critical NonGaussian
open Selection.Speed (spacing)

/-- Physical one-radius and contact inputs for the angular argument.
A diagonal constant or a pair limit is not part of these data. -/
structure Observation (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (δ : FieldLaw 2 → ℝ) (M U : ℝ → ℝ → ℝ → ℝ)
    (b : ℕ → ℝ) (B : ℝ) where
  sector : Sector M U B
  aperture : Aperture b B
  mean_measurable : Measurable (fun z : (ℝ × ℝ) × ℝ => M z.2 z.1.1 z.1.2)
  endpoint_measurable : ∀ k, Measurable (Function.uncurry (U (b k)))
  bound : ∃ C : ℝ, 0 ≤ C ∧ Diagonal (M ∘ b) C
  radial : ℕ → ℝ → ℝ
  work : ℕ → ℝ → ℝ → ℝ
  variation : Variation (M ∘ b) radial work
  shoulder : Shoulder
  experiment : Experiment (clusterLaws ν S p)
  column : ∀ t : ℕ → ℝ, ∀ P ∈ clusterLaws ν S p, Tendsto t atTop atTop →
    Tendsto (fun i => law ν S (probeUnit ν S p) (spacing (t i))) atTop (𝓝 P) →
    Radial radial t (fun s => δ (Orbit.timeAct p s P)) ∧
    ∃ e : Expense work t, ∀ σ : ℕ → ℕ, StrictMono σ →
      (∀ a, Tendsto (fun z : ℕ × ℕ => e.cost a z.1 (σ z.2)) angles (𝓝 0)) →
      Contact experiment shoulder (U ∘ b) (t ∘ σ) P (speed (Orbit.timeAct p) δ P)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {δ : FieldLaw 2 → ℝ} {M U : ℝ → ℝ → ℝ → ℝ} {B : ℝ}
  {b : ℕ → ℝ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

namespace Observation

variable (H : Observation ν S p δ M U b B)

include H in
theorem measurable (k : ℕ) : Measurable (Function.uncurry ((M ∘ b) k)) :=
  H.mean_measurable.comp (show Measurable (fun z : ℝ × ℝ => (z, b k)) from
    measurable_id.prodMk measurable_const)

/-- First identify the offset using the pressure experiment on the real
angular endpoint. The two-radius mean is recovered from single-radius
variation on the very same selected column. -/
def source (T : Secant ν S p δ) (hT : T.Budget)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    Source ν S p δ (M ∘ b) where
  arm := T
  budget := hT
  order := H.sector.samples H.aperture
  measurable := H.measurable
  bound := H.bound
  shoulder := H.shoulder
  experiment := H.experiment
  column := by
    intro t P hP ht hl
    obtain ⟨hr, e, hc⟩ := H.column t P hP ht hl
    obtain ⟨_, _, hd⟩ := H.bound
    have hf (u v : ℝ) : IntervalIntegrable (fun s => δ (Orbit.timeAct p s P)) volume u v := by
      have hi := (T.interval hν hS hp hT hP u v).const_mul Real.pi⁻¹
      simpa only [speed, ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul] using hi
    obtain ⟨σ, c, hσ, hm, hw⟩ := H.variation.extract e hf hr (H.sector.samples H.aperture)
      (hd.mono fun _ hk => ht.eventually hk)
    have hf' := T.trace hν hS hp hT hP (c := c) (ht.comp hσ.tendsto_atTop) hd hm
    have hu := H.sector.endpoint H.aperture.small H.aperture.small hm
    exact ⟨σ, c, hσ.tendsto_atTop, hm,
      (hc σ hσ hw).change hf' H.endpoint_measurable hu H.measurable hm⟩

/-- Use the power mixture at the actual transport apertures. Its
measurement, monotonicity and late diagonal ceiling are all derived. -/
def power (T : Secant ν S p δ) (hT : T.Budget)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hi : Inner M ρ B) {z : ℝ} (hz : Real.exp z ≤ B) :
    Source ν S p δ (mixture M ρ ∘ opening z) :=
  (H.source T hT hν hS hp).change hν hS hp
    (H.sector.inner_samples hi (opening_valid hz))
    (fun k => measurable_mixture H.mean_measurable (opening z k))
    (fun ht hr => H.sector.average hi ht H.aperture.small (opening_valid hz).small hr)

end Observation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end

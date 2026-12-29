module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Action.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Collar.Lattice.Transport
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exhaust.Exterior.Observation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Pull

/-! A transported exterior record contains the limits of readings whose
sampled sites stay outside the hole. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Action

open Critical Scaling Filter MeasureTheory Set Strong
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord)
open Recovery.Plane.Hole (Reading)
open Recovery.Plane.Embedding (physical realVector)
open Footprint.Exterior (observations)
open Footprint.Exterior.Grid (sites)
open scoped Topology ComplexInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {Y : Set ℂ}
    (hY : Transports ρ ν.toMeasure μ π G
      (fun i => Contact.sampledInformation (a i) Yᶜ) (Footprint.J μ (closure Y)ᶜ))

include hu hY in
private theorem exterior_limit {x : Lp ℝ 2 μ.toMeasure}
    (hx : x ∈ observations r U (fun i => sites (a i) Yᶜ)) :
    x ∈ lpMeas ℝ ℝ (Footprint.J μ (closure Y)ᶜ) 2 μ.toMeasure := by
  obtain ⟨f, C, hb, hf, hw⟩ := hx
  exact Contact.weak (P := Transport.record μ.toMeasure hY.limit) (r.germ_limit (J := ⟨_, hY.limit⟩) hY)
    (k := id) (tendsto_id.mono_left hu) hb hf hw

include hu hY in
/-- The real weak limit of the original sampled readings belongs to the
transported record of the exterior. -/
theorem weak_mem_record (b : ℕ → Reading)
    (hstay : ∀ᶠ i in U, ∀ k ∈ (b i).s, Contact.planePosition (a i) k.1 ∉ Y)
    {x : Lp ℝ 2 μ.toMeasure}
    (hw : ∀ y : Lp ℝ 2 μ.toMeasure,
      Tendsto (fun i => inner ℝ (Transport.embed r.field y) (pullReading (r.mesh i) (b i)))
        U (𝓝 (inner ℝ y x))) :
    x ∈ lpMeas ℝ ℝ (Footprint.J μ (closure Y)ᶜ) 2 μ.toMeasure := by
  let f (i : ℕ) := pullReading (r.mesh i) (b i)
  have hnorm (i : ℕ) : ‖f i‖ ≤ 1 := by
    have hb : ∀ᵐ ξ ∂ρ, ‖f i ξ‖ ≤ 1 :=
      (pullReading_ae (r.mesh i) (b i)).mono fun ξ he => by
        change ‖pullReading (r.mesh i) (b i) ξ‖ ≤ 1
        rw [he, Function.comp_apply, Real.norm_eq_abs]
        exact (b i).le_one _
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound zero_le_one hb
  apply exterior_limit r hu hY
  refine ⟨f, 1, .of_forall hnorm, ?_, hw⟩
  filter_upwards [hstay] with i hi
  have he : f i = Hole.Pull.pull (r.mesh i) (b i) :=
    Lp.ext ((pullReading_ae (r.mesh i) (b i)).trans (Hole.Pull.pull_ae (r.mesh i) (b i)).symm)
  rw [he]
  exact Hole.Pull.pull_mem (r.mesh i) (b i) (sites (a i) Yᶜ)
    fun k hk => ⟨k.1, hi k hk, rfl⟩

include hν hS ha hl hn hu hv hY in
/-- Exterior support is retained by the real weak limit that gives all
magnetic overlaps in the physical ultraproduct. -/
theorem weak_record (b : ℕ → Reading)
    (hstay : ∀ᶠ i in U, ∀ k ∈ (b i).s, Contact.planePosition (a i) k.1 ∉ Y) :
    ∃ (x : Lp ℝ 2 μ.toMeasure) (hx : x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure),
      (x ∈ lpMeas ℝ ℝ (Footprint.J μ (closure Y)ᶜ) 2 μ.toMeasure) ∧
      (∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1) ∧
      (∀ y : space μ, ⟪physical r hν hS ha hl hn hu hv y,
        Light.Ultra.vector V (Reading.waveSeq b)⟫ = ⟪y, realVector x hx⟫) ∧
      ∀ y : Lp ℝ 2 μ.toMeasure,
        Tendsto (fun i => inner ℝ (Transport.embed r.field y) (pullReading (r.mesh i) (b i)))
          U (𝓝 (inner ℝ y x)) := by
  obtain ⟨x, hx, hb, hp, hw⟩ := weak r hν hS ha hl hn hu hv b
  exact ⟨x, hx, weak_mem_record r hu hY b hstay hw, hb, hp, hw⟩

include r hu hY in
/-- A mean-square limit of exterior readings is represented in the
transported exterior record of the field. -/
theorem strong_record {f : Field 2 → ℝ} (hf : MemLp f 2 μ.toMeasure) (b : ℕ → Reading)
    (hstay : ∀ᶠ i in U, ∀ k ∈ (b i).s, Contact.planePosition (a i) k.1 ∉ Y)
    (hlim : Tendsto (fun i => ∫ ξ, ((b i).value (π i ξ) - f (G ξ))^2 ∂ρ) U (𝓝 0)) :
    AEStronglyMeasurable[Footprint.J μ (closure Y)ᶜ] f μ.toMeasure := by
  have hm := exterior_limit r hu hY
    (Scaling.Recovery.Plane.Arm.Exhaust.observations_of_exterior_tables r hf b hstay hlim)
  exact (mem_lpMeas_iff_aestronglyMeasurable.mp hm).congr hf.coeFn_toLp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Action
end

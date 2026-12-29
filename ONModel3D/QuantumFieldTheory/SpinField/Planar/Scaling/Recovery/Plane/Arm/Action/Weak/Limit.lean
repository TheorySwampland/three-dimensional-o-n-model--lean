module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reading.Lattice
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Pull

/-! Weak limits of bounded finite plane readings in the field record. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Action

open Critical Scaling Filter MeasureTheory StatisticalMechanics Strong
open NonGaussian (betaChi)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord)
open Recovery.Plane.Hole (Reading)
open Recovery.Plane.Hole.Pull (pull_ae pull_mem)
open scoped Topology RealInnerProductSpace

/-- The reading as a real vector on the common sampling space. -/
def pullReading {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {π : Ξ → SpinConfiguration 2}
    (hp : MeasurePreserving π ρ ν.toMeasure) (b : Reading) : Lp ℝ 2 ρ :=
  Hole.Pull.pull hp b

theorem pullReading_ae {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {π : Ξ → SpinConfiguration 2}
    (hp : MeasurePreserving π ρ ν.toMeasure) (b : Reading) :
    ⇑(pullReading hp b) =ᵐ[ρ] b.value ∘ π :=
  pull_ae hp b

variable {Ξ : Type*} [MeasurableSpace Ξ]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)

include hν hS ha hl hn hu in
/-- Every sequence of unit plane readings has a real weak limit in the
zero-plane record, preserving its almost-everywhere unit bound. -/
theorem weak_limit (b : ℕ → Reading) :
    ∃ x : Lp ℝ 2 μ.toMeasure, x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure ∧
      (∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1) ∧
      ∀ y : Lp ℝ 2 μ.toMeasure,
        Tendsto (fun i => ⟪Transport.embed r.field y, pullReading (r.mesh i) (b i)⟫)
          U (𝓝 ⟪y,x⟫) := by
  let A : ℕ → Set Site := fun _ => {x | x 0 = 0}
  let f (i : ℕ) := pullReading (r.mesh i) (b i)
  have hb (i : ℕ) : ∀ᵐ ξ ∂ρ, |f i ξ| ≤ 1 :=
    (pullReading_ae (r.mesh i) (b i)).mono fun ξ he => by
      change |pullReading (r.mesh i) (b i) ξ| ≤ 1
      rw [he, Function.comp_apply]
      exact (b i).le_one _
  have hnorm (i : ℕ) : ‖f i‖ ≤ 1 := by
    have h := Lp.norm_le_of_ae_bound (f := f i) zero_le_one
      ((hb i).mono fun ξ hξ => (Real.norm_eq_abs _).trans_le hξ)
    simpa [measureUnivNNReal] using h
  have hf (i : ℕ) : f i ∈ Hole.Reduce.view (r.mesh i) (A i) :=
    pull_mem (r.mesh i) (b i) (A i) fun _ _ => rfl
  obtain ⟨x, hx, hw⟩ := Footprint.Exterior.Weak.extract
    (Transport.embed r.field) U (fun i => Hole.Reduce.view (r.mesh i) (A i))
    (.of_forall hnorm) (.of_forall hf)
  exact ⟨x, Footprint.Exterior.plane r hν hS ha hl hn hu
    (.of_forall fun _ _ h => h) (show x ∈ Footprint.Exterior.observations r U A from hx),
    Footprint.Exterior.bounded r.field zero_le_one (.of_forall hb) hw, hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Action
end

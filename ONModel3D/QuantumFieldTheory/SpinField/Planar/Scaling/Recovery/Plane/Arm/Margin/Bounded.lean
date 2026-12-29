module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Heat

/-! Positive heat control of a plane reading puts its projected vacuum vector
in the magnetic range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Margin

open Critical Scaling Strong Filter MeasureTheory
open Scaling.Equator.Loop.Time
open Scaling.Equator.Contact.Outer.Multiply
open Light.Plane (nested nested_le)
open Hole (Reading)
open NonGaussian (betaChi)
open scoped Topology ComplexInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "V" => nested U W
local notation "hv" => nested_le U hW
local notation "realize" => Light.Plane.realize hν hv (ht.mono_left hu)
local notation "inject" => Light.Plane.inject hν hv (ht.mono_left hu)
local notation "j" => Embedding.j r hν hS ha hl hn hu hv ht he

theorem bounded (b : ℕ → Reading)
    (hheat : ∀ s : ℝ, 0 < s →
      (Light.Plane.clock hν t).evolution V ((s : ℂ) * Complex.I)
        (Light.Ultra.vector V (Reading.waveSeq b)) ∈
          LinearMap.range (Embedding.physical r hν hS ha hl hn hu hv).toLinearMap) :
    Light.Recover.pullback realize (Magnetic.op V b)
      (Light.Plane.origin hν hv (ht.mono_left hu)) ∈ Set.range j := by
  let D := Light.Plane.clock hν t
  let η := Light.Ultra.vector V (Reading.waveSeq b)
  obtain ⟨y, hy⟩ := Footprint.Exterior.Heat.project_mem D V ((inject).comp j) η hheat
  change inject (j y) = (D.regular V).orthogonalProjectionOnto η at hy
  refine ⟨y, ?_⟩
  apply ext_inner_left ℂ
  intro x
  rw [Light.Recover.pullback_inner, Light.Plane.realize_origin, Magnetic.op,
    Reading.multiplier_state, ← (inject).inner_map_map, hy,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Margin
end

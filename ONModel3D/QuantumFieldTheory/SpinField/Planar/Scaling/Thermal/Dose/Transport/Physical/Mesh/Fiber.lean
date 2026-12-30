module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sector.Correspondence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sector.Countable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Quarter.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright.Generate

/-! All labels and the unit-disk preparation data on one realizing grid,
with an arbitrary closed choice of invariant subspace. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time
open Equator.Rigid.Special
open Equator.Rigid.Special.Axis.Dilation (Space Speed core unit Reality.plane)
open Equator.Plane.Bridge (Config)
open Light.Plane (nested nested_le origin localNet Hilbert)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Arm.Diagonal (net)
open Planar.Recovery.Plane.Embedding (j)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Diamond.Domain
open UniqueCFT.Entropy.Pressure (heat)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {X : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {p : RealTest}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π X (fun i => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S (probeUnit ν S p) (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "Ω" => origin hν v₀ τ
local notation "N" => localNet hν v₀ τ
local notation "J" => j r hν hS ha hl hn hu v₀ ht he
local notation "D₀" => net (Light.Plane.realize hν v₀ τ) N J
local notation "G" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hW ht he
local notation "T" => Planar.Recovery.Plane.Cone.Physical.translation hν hW τ
local notation "Θ" => Reality.plane hν v₀ τ


open Equator.Rigid.Special.Axis.Dilation (Dilates dilation)
open UniqueCFT.Modular.Sector (DiskLaw)
open UniqueCFT.Entropy.Sector (Rays)

open Equator.Loop.Time.Light.Symmetry (stabilizer)
open Thermal.Exclusion.Detection.Positive.Cross.Signed (Sector)
open Invariant (Correspondence)

namespace Surface

variable (d : Surface r hν hS ha hl hn hu hW ht he)
    (I : Submodule ℂ (Hilbert hν (nested_le U hW) (ht.mono_left hu)))
    (hI : IsClosed (I : Set (Hilbert hν (nested_le U hW) (ht.mono_left hu))))

local notation "F" => fiber d.heated I hI
local notation "V" => value d.heated I hI
local notation "K" => unitRadial (inversion d.speed) (scaling d.speed) (heat d.space.clock)
local notation "L" => motion d.stage d.heated I hI

theorem model (hp : p ≠ 0) : Invariant.Model N D₀ Ω (inversion d.speed) K d.projection J :=
  Invariant.physical_model r hν hS ha hl hn hu hW ht he hp d.space d.speed d.stage
    d.geometric d.heated d.range

theorem vacuum : ∃ ω : (F).E, V ω = Ω :=
  value_onto d.heated I hI (d.stage.real _ d.stage.vacuum)

theorem reading : Quarter.Reading (N (disc 1)) Ω (inversion d.speed) (scaling d.speed) (heat d.space.clock) := by
  rw [disc_disk hν hS ha hl hn hu hW ht he]
  exact Quarter.disk_reading d.speed d.space

include d in
theorem generates : Bright.Generates (N (disc 1)) (upper hν hW τ) := by
  obtain ⟨_,_,⟨B⟩⟩ := d.heated.board
  exact Bright.positive_generates r hν hS ha hl hn hu hW ht he B Metric.isOpen_ball Metric.isBounded_ball

theorem labels (hp : p ≠ 0) :
    ∃ Γ : Type, ∃ _ : AddCommGroup Γ, Countable Γ ∧
      ∃ (A : Alphabet (stabilizer N J) Γ) (W₀ : Sector F Γ),
        Correspondence A d.stage d.heated I hI W₀ := by
  have hd := d.model r hν hS ha hl hn hu hW ht he hp
  obtain ⟨Γ,hΓ,⟨A⟩⟩ := hd.alphabet
  have hu' := physical_unique hν hS ha hl hn hu hW ht he d.space
  obtain ⟨W₀,hw⟩ := hd.correspondence A d.stage d.geometric d.heated I hI hu'
  exact ⟨Γ,hΓ,countable_labels F W₀.charge W₀.distinct,A,W₀,hw⟩

end Surface

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh

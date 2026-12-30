module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sector.Grid

/-! A common gauge on a fixed physical realization. The disk
columns and the annular observations can use the same choices
of labels and the same arbitrary invariant subspace. -/

@[expose] public section
noncomputable section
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

open Thermal.Exclusion.Detection.Positive.Cross.Ratio (frame)
open Thermal.Exclusion.Detection.Positive.Cross.Signed (Label)
open Thermal.Exclusion.Detection.Positive.Disk.Cone (Realizes Member)
open Thermal.Exclusion.Detection.Mixing (Order)
open Thermal.Exclusion.Delete.Exterior (System)
open Thermal.Exclusion.Detection.Physical.Calibration (Coordinates)
open Thermal.Exclusion.Detection.Physical.Calibration.Projection (represented)
open TopologicalSpace (SeparableSpace)

local notation "A₀" => Axis.Purity.frame hν hW τ (realizes hν hu hW ht d.heated I hI)
local notation "D₁" => localized d.heated I hI (N (disc 1))
local notation "D₂" => Physical.labels d.heated I hI (N (disc 1))
local notation "o₀" => Thermal.Exclusion.Detection.Positive.Disk.origin

variable {u : ℕ → ℕ}

open Thermal.Exclusion.Detection.Positive.Disk.Slit (Prepared LocalTest plain)

open Thermal.Exclusion.Detection.Positive.Cross.Ordered (inside)
open Equator.Rigid (Measured)
open Thermal.Exclusion.Wall.Separation (Window)
open Uniqueness (Checks)
open Selection.Threshold (band)

variable {k : ℕ} {b : ℝ} (hp : p ≠ 0) (hw : Measured ν S p)
    (hr : Uniqueness.Realizes ν S p u μ)

def Separation (hr : Uniqueness.Realizes ν S p u μ) : Prop :=
  ∀ {Γ : Type} [AddCommGroup Γ] [Countable Γ]
    (B : Alphabet (stabilizer N J) Γ) (W₁ : Sector F Γ),
    Correspondence B d.stage d.heated I hI W₁ →
    ∀ Y : W₁.Family (frame A₀ L) (fun _ => plain F U u),
      ∀ i, W₁.Cleared (j := id) Y i hr (inside U (Ultrafilter.of (atTop : Filter ℕ)))

include hp hr in
theorem family (ha' : a = Window.mesh hr) (hs : System A₀ L u k b)
    (hsep : d.Separation r hν hS ha hl hn hu hW ht he I hI hr) :
    ∃ Γ : Type, ∃ _ : AddCommGroup Γ, ∃ (B : Alphabet (stabilizer N J) Γ)
      (W₁ : Sector F Γ) (Y : W₁.Family (frame A₀ L) (fun _ => plain F U u)),
      Correspondence B d.stage d.heated I hI W₁ ∧
      ∀ i, W₁.Cleared (j := id) Y i hr (inside U (Ultrafilter.of (atTop : Filter ℕ))) := by
  obtain ⟨Γ,hΓ,hct,B,W₁,c⟩ := d.labels r hν hS ha hl hn hu hW ht he I hI hp
  obtain ⟨o,ho⟩ := d.vacuum r hν hS ha hl hn hu hW ht he I hI
  obtain ⟨Y⟩ := d.prepare r hν hS ha hl hn hu hW ht he I hI ho
    (hr.strict.tendsto_atTop.mono_left hu)
    (d.prepared r hν hS ha hl hn hu hW ht he I hI ho (aligned hr he ha') hr.pos) hp hs c
  exact ⟨Γ,hΓ,B,W₁,Y,c,hsep B W₁ c Y⟩

end Surface
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh
end

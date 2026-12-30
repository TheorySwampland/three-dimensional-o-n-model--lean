module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Resource
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sector.Family
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Use a common supply of physical disk operators for the two
positive trial legs and the whole family of signed tests. -/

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
open Thermal.Exclusion.Detection.Positive.Disk.Slit (Lift)

theorem slit {o : (F).E} (ho : V o = Ω) (hu' : Tendsto u (U : Filter ℕ) atTop)
    (hprep : Prepared A₀ L u o D₁) (χ : (F).Charge) (t₀ : ℝ) (h₀ : 0 < t₀)
    (Z : (F).E →L[ℝ] (F).E) (hz : Z ∈ D₂) : Nonempty (Lift (P := F) (frame A₀ L t₀) u t₀ Z) := by
  let : SeparableSpace (F).E := d.separable r hν hS ha hl hn hu hW ht he I hI
  have hc := d.coordinates r hν hS ha hl hn hu hW ht he I hI h₀
  exact hprep.slit hu' h₀ (represented hc)
    (d.vacuum_at r hν hS ha hl hn hu hW ht he I hI ho t₀ h₀)
    (fiber_order d.heated I hI χ) (d.local_test r hν hS ha hl hn hu hW ht he I hI Z hz)

theorem prepare {o : (F).E} (ho : V o = Ω) (hu' : Tendsto u (U : Filter ℕ) atTop)
    (hprep : Prepared A₀ L u o D₁)
    {Γ : Type} [AddCommGroup Γ] {B : Alphabet (stabilizer N J) Γ} {W₁ : Sector F Γ}
    {k : ℕ} {b : ℝ} (hp : p ≠ 0) (hs : System A₀ L u k b)
    (c : Correspondence B d.stage d.heated I hI W₁) :
    Nonempty (W₁.Family (frame A₀ L) (fun _ => plain F U u)) := by
  refine c.family B d.stage d.geometric d.heated I hI
    (d.model r hν hS ha hl hn hu hW ht he hp) Current.bounded_twist hs hu'
    (d.reading r hν hS ha hl hn hu hW ht he)
    (d.generates r hν hS ha hl hn hu hW ht he) ho ?_
  intro χ hχ Z hz hp' hm
  exact hprep.column (d.vacuum_at r hν hS ha hl hn hu hW ht he I hI ho)
    hu' hχ ⟨hz,hp',hm⟩

end Surface
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh
end

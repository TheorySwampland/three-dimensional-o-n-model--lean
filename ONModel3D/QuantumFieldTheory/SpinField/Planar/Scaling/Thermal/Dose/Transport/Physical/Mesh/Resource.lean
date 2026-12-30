module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Scale.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Integer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Slit.Labels
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Projection.Density

/-! The calibrated coordinates and the vacuum are available in
every positive gauge. The same physical fiber may use any closed
choice of spatially invariant subspace. -/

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

open Thermal.Exclusion.Detection.Positive.Disk.Slit (Prepared LocalTest plain)

theorem separable : SeparableSpace (F).E := by
  let : SeparableSpace (Hilbert hν v₀ τ) :=
    Planar.Recovery.Plane.Physical.separable hν hS ha hl hn hu hW ht he
  have hv : Isometry V := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [dist_eq_norm,← value_sub,value_norm,dist_eq_norm]
  exact hv.isEmbedding.separableSpace

theorem coordinates {b : ℝ} (hb : 0 < b) :
    Coordinates (P := F) hν hW τ (frame A₀ L b) (fun x => V ((L).L b x)) where
  fixed _ := value_real ..
  lift i x := by
    rw [Thermal.Exclusion.Detection.Positive.Cross.Ratio.lift _ _ hb,Axis.Purity.frame_lift]

theorem vacuum_at {o : (F).E} (ho : V o = Ω) (b : ℝ) (hb : 0 < b) :
    Realizes (P := F) (frame (P := F) A₀ L b) (fun _ => o₀) o :=
  (d.coordinates r hν hS ha hl hn hu hW ht he I hI hb).vacuum (x := o)
    (Thermal.Exclusion.Detection.Physical.Calibration.Scale.vacuum d.stage d.heated I hI ho b)

theorem local_test (Z : (F).E →L[ℝ] (F).E) (hz : Z ∈ D₂) : LocalTest F D₁ Z := by
  obtain ⟨Y,hY,ht,hp,rfl⟩ := hz
  refine ⟨(lift_norm d.heated I hI Y (d.heated.real_keeps hp)).trans ht,?_,
    ⟨Y,hY,value_lift d.heated I hI Y (d.heated.real_keeps hp)⟩⟩
  intro x hx
  rw [value_positive,value_lift]
  exact hp _ ((value_positive d.heated I hI x).mp hx)

end Surface
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh
end

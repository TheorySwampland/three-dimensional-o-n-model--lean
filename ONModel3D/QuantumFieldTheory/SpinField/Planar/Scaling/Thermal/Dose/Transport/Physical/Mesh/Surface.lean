module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Centre
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Geometric.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Physics.Compose
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade.Limit

/-! Each physical grid of a measured law has the dilation and inversion,
the cone of positive vectors, and a compact radial heat. -/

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

/-- The physical data on the prescribed realization. -/
structure Surface where
  kinematics : Kinematics G
  disks : DiskLaw G
  rays : Rays G
  rotations : ℝ → Motion (Hilbert hν v₀ τ)
  space : Space G T rotations
  speed : Speed G T
  dilates : Dilates G T (dilation speed.future)
  stage : Stage N D₀ (upper hν hW τ) Ω (inversion speed) Θ (scaling speed) (heat space.clock)
  geometric : Geometric D₀ (inversion speed) Θ (scaling speed)
  projection : Hilbert hν v₀ τ →L[ℂ] Hilbert hν v₀ τ
  heated : Heated N D₀ (upper hν hW τ) Θ (unitRadial (inversion speed) (scaling speed) (heat space.clock)) projection
  range : ∀ x, projection x = x ↔ x ∈ Set.range J

open Critical.Interaction QFTInfra.WightmanAxiom ConformalFieldTheory

theorem of_primary (hp : p ≠ 0) {Δ : ℝ} (hd : Scales μ Δ)
    (hc : Conformal (Equator.Magnetic.kernel μ) Δ) :
    Nonempty (Surface r hν hS ha hl hn hu hW ht he) := by
  obtain ⟨⟨K⟩,hD,hY⟩ := laws hν hS hp hd ha hl hn hu hW ht he
  obtain ⟨V,S₀⟩ := Axis.Dilation.physical_space hν hS ha hl hn hu hW ht he K
  obtain ⟨h,hL⟩ := Axis.Dilation.physical_dilates hν hS ha hl hn hu hW ht he K hD hY
  have hs := physical_stage r hν hS ha hl hn hu hW ht he K S₀ h
  have g := physical_geometric r hν hS ha hl hn hu hW ht he K S₀ h
    (Equator.Quiet.Level.Disk.physical_composes r hν hS ha hl hn hu hW ht he hp hd hc K hD hY S₀ h)
  obtain ⟨m,q,hm⟩ := physical_heated_of_fades r hν hS ha hl hn hu hW ht he K S₀ h g
    (Axis.Purity.Fade.fades hν hW τ)
  exact ⟨K,hD,hY,V,S₀,h,hL,hs,g,m,q,hm⟩

theorem surface (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν S p) :
    Nonempty (Surface r hν hS ha hl hn hu hW ht he) := by
  have hQ : μ ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
  obtain ⟨_,hd,hc⟩ := hw.primary hν hS hp hQ
  exact of_primary r hν hS ha hl hn hu hW ht he hp hd hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Beam.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt.Chamber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Pole.Forecast

/-! The change of gauge for both moving phase observations on
the specified physical realization. No change of subsequence,
magnetic inclusion or transverse cutoff is needed. -/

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

namespace Surface

variable (d : Surface r hν hS ha hl hn hu hW ht he)
    (I : Submodule ℂ (Hilbert hν (nested_le U hW) (ht.mono_left hu)))
    (hI : IsClosed (I : Set (Hilbert hν (nested_le U hW) (ht.mono_left hu))))

local notation "F" => fiber d.heated I hI
local notation "V" => value d.heated I hI
local notation "K" => unitRadial (inversion d.speed) (scaling d.speed) (heat d.space.clock)
local notation "L" => motion d.stage d.heated I hI

open Critical.Interaction
open Thermal.Exclusion.Detection.Positive.Disk (project0)
open Thermal.Exclusion.Detection.Positive.Cross.Plane (embed)
open Thermal.Exclusion.Wall.Separation (Window Annulus)
open Equator.Quiet.Level.Disk (physical_scaling)
open Equator.Quiet.Level.Disk.Path (j_star)
open Equator.Rigid.Special.Axis.Purity (carry)
open Planar.Recovery.Plane.Embedding (lattice)
open Sample.Beam (trace screen_limit trace_real trace_scale)
open QFTInfra.WightmanAxiom

variable {u : ℕ → ℕ} (h : Uniqueness.Realizes ν S p u μ) (ha' : a = Window.mesh h)

local notation "A" => Axis.Purity.frame hν hW τ (realizes hν hu hW ht d.heated I hI)

include ha'

theorem screen {t₀ : ℝ} (g f : Annulus t₀) (s w : ℝ) (e : Bool)
    {x : (F).E} (hx : V x = J (trace μ e g.val f.val s w)) :
    Thermal.Exclusion.Detection.Positive.Disk.Cone.Realizes (P := F) A
      (fun i => project0 (Sample.Tilt.screen h hS g f s w e i)) x := by
  let y := trace μ e g.val f.val s w
  have hm : Tendsto (fun i => dist (carry hν ((lattice r y).val i))
      ((A).lift i x)) U (𝓝 0) := by
    simp only [Axis.Purity.frame_lift,hx]
    exact Axis.Purity.reading_close hν τ
      (Axis.MagneticNet.j_whole r hν hS ha hl hn hu hW ht he y)
  have hh : Tendsto (fun i => dist (embed (project0 (Sample.Tilt.screen h hS g f s w e i)))
      (carry hν ((lattice r y).val i))) atTop (𝓝 0) := by
    subst a
    exact screen_limit h hS hν hn r g f s w e
  have hc := (hh.mono_left hu).add hm
  rw [add_zero] at hc
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_triangle ..) hc

theorem magnetic {Δ : ℝ} (hp : p ≠ 0) (hd : Scales μ Δ)
    (hc : Conformal (Equator.Magnetic.kernel μ) Δ) : Sample.Tilt.Magnetic h hS A L Δ := by
  intro q g f e s w _ _
  have hv : (Θ).act (J (trace μ e g.val f.val s w)) = J (trace μ e g.val f.val s w) := by
    rw [j_star r hν hS ha hl hn hu v₀ ht he,trace_real]
  obtain ⟨x,hx⟩ := value_onto d.heated I hI hv
  refine ⟨x,d.screen r hν hS ha hl hn hu hW ht he I hI h ha' g f s w e hx,
    d.screen r hν hS ha hl hn hu hW ht he I hI h ha' _ _ _ _ e ?_⟩
  change V (spread d.stage d.heated I hI q.val x) = _
  rw [value_spread,hx,physical_scaling r hν hS ha hl hn hu hW ht he hp hd hc
    d.kinematics d.disks d.rays d.space d.speed q.property,trace_scale hd q e g f]

end Surface
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh
end

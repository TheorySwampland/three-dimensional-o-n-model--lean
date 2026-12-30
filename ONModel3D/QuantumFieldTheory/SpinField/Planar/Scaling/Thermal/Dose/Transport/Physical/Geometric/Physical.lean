module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Geometric
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Magnetic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Physical

/-! The physical space of a realizing grid has boards at all places. Its inversion and its
dilation normalize the multipliers as soon as they act on the magnetic vectors by changes
of the plane. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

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
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π X (fun i => Planar.Recovery.Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 μ))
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


include r in
theorem physical_room : Room N D₀ (upper hν hW τ) Ω := by
  have hm := Planar.Recovery.Plane.Arm.Magnetic.magnetic r hν hS ha hl hn hu hW ht he
  have g := Equator.Rigid.Special.Axis.Trace.actual_grid hν hS ha hl hn hu hW ht he
  refine {
    masa := hm.masa
    mono := Light.Plane.localNet_mono hν v₀ τ
    apart := fun O O' ho ho' hd => ?_
    cyclic := Planar.Recovery.Plane.Physical.cyclic hν hS ha hl hn hu hW ht he
    boards := fun _ _ hb hx => board_at r hν hS ha hl hn hu hW ht he hb hx
    localize := hm.localize }
  rw [← g.plane ho, ← g.plane ho', UniqueCFT.Entropy.Pulse.planeNet_open _ ho, UniqueCFT.Entropy.Pulse.planeNet_open _ ho']
  exact g.surface.locality _ _ (UniqueCFT.Geometry.Pulse.isOpen_develop ho') (UniqueCFT.Geometry.Pulse.isOpen_develop ho)
    fun p hp q hq => UniqueCFT.Geometry.Pulse.spacelike_develop hd.symm hp hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

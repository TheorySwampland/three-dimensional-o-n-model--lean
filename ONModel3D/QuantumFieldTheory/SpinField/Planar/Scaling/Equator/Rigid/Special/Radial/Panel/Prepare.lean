module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Scale.Prepared
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel.Label
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Motion
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Magnetic

/-! Calibrate a slit for an arbitrary positive contraction in
the unit disk. The geometric realization supplies the coordinates
and the independent ordered summand supplies the lattice. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel

open NonGaussian Critical MeasureTheory Filter
open Equator.Loop.Time.Light.Plane (origin origin_norm Hilbert nested_le localNet)
open Axis.Purity.Insert (Grid)
open Planar.Recovery.Plane (Realization)
open Thermal.Dose.Transport.Physical
open Thermal.Exclusion.Detection.Positive.Cross.Ratio (frame lift)
open Thermal.Exclusion.Detection.Positive.Disk.Slit (Lift)
open Thermal.Exclusion.Detection.Physical.Calibration (dilated)
open Thermal.Exclusion.Detection.Physical.Calibration.Projection (represented)
open Thermal.Exclusion.Detection.Physical.Calibration (Coordinates)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν u t)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (c : Realization ρ ν.toMeasure g.Q π Y
      (fun i => Planar.Recovery.Strong.Mesh.field g.F (probeUnit ν g.F g.p) (g.a i)))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (d : Thermal.Dose.Transport.Physical.Mesh.Surface c hν g.raw g.vanishing g.limit hn
      g.large hW g.speed g.scale)
    (I : Submodule ℂ (Hilbert hν (nested_le u hW) g.tends))
    (hI : IsClosed (I : Set (Hilbert hν (nested_le u hW) g.tends)))
    {N : ℕ → ℕ} {a : ℝ}
    (hN : Tendsto (fun i => (N i:ℝ)/Real.exp (t i)) u (𝓝 1))

local notation "Ω" => origin hν (nested_le u hW) g.tends
local notation "F" => fiber d.heated I hI
local notation "V" => value d.heated I hI
local notation "L" => motion d.stage d.heated I hI
local notation "A₀" => Axis.Purity.frame hν hW g.tends
  (realizes hν g.large hW g.speed d.heated I hI)
local notation "Z" => labels d.heated I hI (localNet hν (nested_le u hW) g.tends (disc 1))

include hN in
set_option maxHeartbeats 1200000 in
theorem prepare (hpos : ∀ i, 0 < N i) (ha : 0 < a)
    {T : (F).E →L[ℝ] (F).E} (hT : T ∈ Z) : Nonempty (Lift (frame A₀ L a) N a T) := by
  let h := all_parts d.heated
  let G := fiber h I hI
  let B := Axis.Purity.frame hν hW g.tends (realizes hν g.large hW g.speed h I hI)
  let K := motion d.stage h I hI
  obtain ⟨o,ho⟩ := d.vacuum c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale I hI
  obtain ⟨χ⟩ := part d.heated I hI (origin_norm hν (nested_le u hW) g.tends)
  let : TopologicalSpace.SeparableSpace G.E :=
    d.separable c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale I hI
  have hc : Coordinates (P := G) hν hW g.tends (frame B K a)
      (fun x => value h I hI (K.L a x)) := by
    refine ⟨fun _ => value_real ..,fun i x => ?_⟩
    rw [lift B K ha,Axis.Purity.frame_lift]
  have hv := hc.vacuum (P := G) (x := o)
    (j := fun x => value h I hI (K.L a x))
    (Thermal.Exclusion.Detection.Physical.Calibration.Scale.vacuum d.stage h I hI ho a)
  have hp := dilated hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale
    hN hpos d.stage d.geometric h I hI (o := o) ho
  have ht := d.local_test c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale I hI T hT
  obtain ⟨l⟩ := hp.slit (Axis.Purity.Plate.scale_atTop g.tends hN) ha (represented hc) hv
    (fiber_order h I hI χ) (test d.heated I hI ht)
  refine transfer d.heated I hI ?_ l
  intro i x
  exact (lift A₀ L ha i x).trans (lift B K ha i x).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel
end

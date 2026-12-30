module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary.Access
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Heat.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Physical.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Board

/-! Access to the local zero test on the real physical frame.
The vacuum belongs to the magnetic subspace, and every distant
disk is cyclic in the same frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary

open Thermal.Dose.Transport.Physical Thermal.Dose.Transport.Physical.Mesh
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

variable (d : Surface r hν hS ha hl hn hu hW ht he)
    (I : Submodule ℂ (Hilbert hν (nested_le U hW) (ht.mono_left hu)))
    (hI : IsClosed (I : Set (Hilbert hν (nested_le U hW) (ht.mono_left hu))))

local notation "F" => fiber d.heated I hI
local notation "V" => value d.heated I hI
local notation "L" => motion d.stage d.heated I hI
local notation "A" => Axis.Purity.frame hν hW τ (realizes hν hu hW ht d.heated I hI)


theorem physical {n : ℕ → ℕ} (hN : Tendsto (fun i => (n i : ℝ) / Real.exp (t i)) U (𝓝 1))
    (hpos : ∀ i, 0 < n i) : Access A n := by
  obtain ⟨o,ho⟩ := value_onto d.heated I hI (d.stage.real _ d.stage.vacuum)
  have hc : Calibration.Coordinates hν hW τ A V :=
    ⟨value_real d.heated I hI,fun _ _ => rfl⟩
  refine ⟨frame_positive hν hu hW ht d.heated I hI,fiber_order d.heated I hI,
    ⟨o,?_,fun _ => Positive.Cross.Plane.embed Positive.Disk.origin,?_,hc.vacuum ho⟩,?_⟩
  · rw [value_magnetic,ho,d.range]
    exact ⟨_,Planar.Recovery.Plane.Embedding.j_vacuum r hν hS ha hl hn hu v₀ ht he⟩
  · refine .of_forall fun _ => ?_
    filter_upwards [Positive.Disk.Gibbs.constant] with σ hσ
    simpa only [Wall.Separation.Patch.predictOld,integral_const,probReal_univ,one_smul]
      using hσ
  intro b hb
  let : TopologicalSpace.SeparableSpace (Hilbert hν v₀ τ) :=
    Planar.Recovery.Plane.Physical.separable hν hS ha hl hn hu hW ht he
  exact ⟨_,reaches hN hb (fun i => Positive.Disk.size_pos hb (hpos i)) hc
    (realizes hν hu hW ht d.heated I hI) ho
    (Planar.Recovery.Plane.Physical.cyclic hν hS ha hl hn hu hW ht he _
      Metric.isOpen_ball (Metric.nonempty_ball.mpr hb))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary
end

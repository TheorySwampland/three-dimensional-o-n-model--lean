module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Plane.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Plane.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.System
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! On the same realizing grid, a packet with arbitrarily small excess
growth has a forecast represented at the limiting band itself. -/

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

open Thermal.Exclusion.Detection.Mixing (borel Advances)
open Thermal.Exclusion.Delete.Exterior (System)
open Thermal.Exclusion.Delete.Exterior.Motion (change_time)
open Thermal.Dose.Mirror (Packet)
open Real (exp)
open Sample (Strong transmit exchange)
open Selection.Threshold (band)

namespace Surface

variable (d : Surface r hν hS ha hl hn hu hW ht he)
    (I : Submodule ℂ (Hilbert hν (nested_le U hW) (ht.mono_left hu)))
    (hI : IsClosed (I : Set (Hilbert hν (nested_le U hW) (ht.mono_left hu))))

local notation "F" => fiber d.heated I hI
local notation "V" => value d.heated I hI
local notation "K" => unitRadial (inversion d.speed) (scaling d.speed) (heat d.space.clock)
local notation "L" => motion d.stage d.heated I hI
local notation "A" => Axis.Purity.frame hν hW τ (realizes hν hu hW ht d.heated I hI)
local notation "D" => transmit d.stage d.heated I hI

variable {n : ℕ → ℕ} (hN : Tendsto (fun i => (n i : ℝ) / exp (t i)) U (𝓝 1))

include hN

theorem advances (b : ℕ) (k : ℕ → ℕ)
    (hk : Tendsto (fun i => (k i : ℝ)/n i) U (𝓝 (10-exp (-(b:ℝ))))) (x : (F).E) :
    Advances A A k ((L).terminal (exp (-(b:ℝ))) x) (D (((F).heat ^ b) x)) := by
  have hs : 0 < 10-exp (-(b:ℝ)) := by
    have hl : exp (-(b:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
    linarith only [hl]
  have hlim := Axis.Purity.Plate.count_ratio hN hs τ
  refine change_time (Axis.Purity.frame_heat hν hW τ _ hs ?_)
    (Axis.Purity.Plate.scale_atTop τ hN) hs hlim hk
  rw [← Sample.return_time,heat_time hν hS ha hl hn hu hW ht he d.space hs.le]

theorem capture {k : ℕ} {B e : ℝ} (hs : System A L n k B) {b : ℕ → ℕ}
    {Y : ℕ → Stress.Fixed.Observable}
    (h : ∀ α > (0:ℝ), Packet ν (e+α) n b Y) :
    ∃ x ∈ band (F).heat e, Strong A (fun i => borel (10*n i) (exchange (Y i))) (D x) :=
  Sample.capture D (Sample.transmit_injective d.stage d.heated I hI)
    (d.advances r hν hS ha hl hn hu hW ht he I hI hN) hu Current.bounded_twist hs
    (regular d.stage d.heated I hI) h

end Surface

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh

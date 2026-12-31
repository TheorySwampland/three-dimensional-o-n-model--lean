module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Motion.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Column.Result

/-! The time translation identity supplies a common conserved
column for every pair on the encoded physical mesh. Apply the
two-height continuation on the original angular tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane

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


open Detection.Positive.Cross.Ratio (frame)
open Detection.Positive.Cross.Signed (Sector)
open Delete.Exterior (System)
open Wall.Separation (Window)
open Equator.Rigid (Measured)

variable {u : ℕ → ℕ} {k : ℕ} {b : ℝ}

local notation "Q₀" => Detection.Positive.Cross.Ordered.inside U (Ultrafilter.of (atTop : Filter ℕ))

set_option maxHeartbeats 650000 in
theorem separation_of_time (hp : p ≠ 0) (hw : Measured ν S p)
    (hr : Uniqueness.Realizes ν S p u μ) (ha' : a = Window.mesh hr) (hs : System A L u k b)
    (hTime : Turn.Flux.PhysicalTime hν) :
    d.Separation r hν hS ha hl hn hu hW ht he I hI hr := by
  have hq : (Q₀ : Filter (ℕ × ℕ)) ≤ atTop.curry (U : Filter ℕ) := by
    rw [Detection.Positive.Cross.Ordered.inside,IntegerCharge.Exponent.Fusion.Weak.coe_join]
    exact Detection.Positive.Cross.Ordered.width (Ultrafilter.of_le _)
  obtain ⟨T',C,hc⟩ := Turn.Flux.contour_of_time hr hν hS hp hw
    (Turn.Flux.Axis.line_top hq hu) Turn.Flux.Axis.index_top hTime
  intro Γ _ _ B S₁ c Y i
  exact separation_of_lift r hν hS ha hl hn hu hW ht he d I hI hp hw hr ha' hs (by
    intro Γ₁ _ _ H Y₁ hf j
    exact Turn.Flux.Axis.lift hr hq hu hc hf j) B S₁ c Y i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane
end

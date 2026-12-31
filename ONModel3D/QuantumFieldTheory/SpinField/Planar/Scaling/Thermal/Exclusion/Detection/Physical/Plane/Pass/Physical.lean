module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Heat.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Gauge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Integer

/-! The gauge uses the same mesh, physical embedding and
positive disk family as the signed annular experiment. -/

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
theorem separation_of_lift (hp : p ≠ 0) (hw : Measured ν S p)
    (hr : Uniqueness.Realizes ν S p u μ) (ha' : a = Window.mesh hr) (hs : System A L u k b)
    (hmove : ∀ {Γ : Type} [AddCommGroup Γ] [Countable Γ] {H : Sector F Γ}
      (Y : H.Family (frame A L) (fun _ => Detection.Positive.Disk.Slit.plain F U u)), Turn.Fields Y →
      ∀ i, Pass.Lift hr Y i Q₀) :
    d.Separation r hν hS ha hl hn hu hW ht he I hI hr := by
  have hN := Thermal.Dose.Transport.Physical.Mesh.aligned (U := U) hr he ha'
  have h₁ := Heat.physical r hν hS ha hl hn hu hW ht he d I hI hN
  have h₂ := Boundary.physical r hν hS ha hl hn hu hW ht he d I hI hN hr.pos
  have h₃ := Boundary.magnetic r hν hS ha hl hn hu hW ht he d I hI
  have h₄ := Thermal.Dose.Transport.Physical.regular d.stage d.heated I hI
  have hq : (Q₀ : Filter (ℕ × ℕ)) ≤ atTop.curry (U : Filter ℕ) := by
    rw [Detection.Positive.Cross.Ordered.inside,IntegerCharge.Exponent.Fusion.Weak.coe_join]
    exact Detection.Positive.Cross.Ordered.width (Ultrafilter.of_le _)
  subst a
  intro Γ _ _ _ H c Y i
  have hf := Turn.fields Y hs h₁.grows h₄
    (fun j => fiber_terminal d.stage d.geometric d.heated I hI (H.charge j)) c.motion c.adjoint
  exact (hmove Y hf i).cleared (r := r) h₁ h₂ h₃ h₄ hS hp hw hn hq hu hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane
end

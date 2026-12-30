module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run.Lookup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table.Live
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Lower
import Mathlib.Tactic.Linarith

/-! Restore the running measurements and transfer the local
removal estimates from a neighborhood of the reference law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run

open Filter Finset MeasureTheory Reference Stress
open Critical Stress.Fixed Stress.Fixed.Construction Meet
open NonGaussian (betaChi)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Letter.Restart.Symmetry (Group3 bits Adapted Invariant)
open Selection.Letter.Packet.Field.Symmetry (Compatible)
open Selection.Network.Height.Window (readings)
open Selection.Network.Eliminate (low)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Plane (chamber remote)
open Meet.Restart
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Equator.Window.Prediction (gap)
open Equator.Rigid (normalizedLaw Measured)
open Selection.Network.Eliminate (sampleMesh)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {A I : Type} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype I] {q₀ r m L N s : ℕ}
    {ψ : RealTest} {f : Piece.Row q₀ r → RealTest} {R : Tag.Vector (Piece.Row q₀ r) → Law A}
    {e : Tag.Gain} {ε d δ τ freq z t κ C η : ℝ} {g : ↥(box N) → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {h : Tag.Fits ν ε f R e d}
    {hψ : Stair.Interior ψ} {φ : Group3 →* Equiv.Perm A}
    {D : (Tag.Slot (Piece.Row q₀ r) ↥(box N) → ℝ) → Law (A × Tag.Bits)}
    {Q : FieldLaw 2} {p : RealTest} {Δ q : ℝ} [FiniteDimensional ℝ (low Q Δ q)]
    {c r₀ : Spacing}

local notation "K₀" => Lookup.channel ψ f g m z D
local notation "q₁" => Lookup.letters hν S h ψ freq g m z t D L
local notation "P₀" => Lookup.masked hν hS h hψ (Chain.accepted ν g m z t L) freq g m z D L

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem weak_joint (u : Lookup.Joint hν hS h hψ freq δ τ g m z t η D) (hη : η ≤ 1/2) :
    Lookup.Joint hν hS h hψ freq δ τ g m z t (1/2) D := by
  refine ⟨u.rule,?_⟩
  intro l P V d hr ha hu hv
  exact (u.signed hr ha hu hv).trans (mul_le_mul_of_nonneg_right hη hv.nonneg)

theorem raw_removal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (v : Radial.System Q Δ)
    (b : OrthonormalBasis I ℝ (low Q Δ q)) (F : I → readings (chamber 0 c))
    (Y : I → readings (remote 0 unit)) (hm : 2 ≤ m) (hC : 0 < C)
    {U : Set (FieldLaw 2)} (hU : U ∈ 𝓝 Q)
    (hr : ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (sampleMesh r₀ i) ∈ U →
      Removal (Even ν) i (m*i) C η (lowAt hν hS r₀ b F i) (coefAt hν hS r₀ b F Y i)) (L : ℕ) :
    ∃ A > (0:ℝ), ∀ᶠ j in axis ν S p Q m L,
      let i := width (Chain.radius m L j)
      Removal (Even ν) i (m*i) A η (rawAt hν hS r₀ b F i) (coefAt hν hS r₀ b F Y i) := by
  obtain ⟨B,_,hb⟩ := rawAt_bound hν hS r₀ b F
  have hm' : 1 ≤ m := by omega
  have := Signal.axis_countable (Q := Q) (L := L) hν hS hp hm'
  have hl : Tendsto (fun j => law ν S (probeUnit ν S p)
      (sampleMesh r₀ (width (Chain.radius m L j)))) (axis ν S p Q m L) (𝓝 Q) := by
    exact tendsto_of_seq_tendsto fun j hj => Signal.axis_sample hν hS hp hQ v hm' r₀ hj
  refine ⟨max B C,hC.trans_le (le_max_right _ _),?_⟩
  filter_upwards [(Signal.axis_width (ν := ν) (S := S) (p := p) (Q := Q) hm' L).eventually hr,hl.eventually hU] with j hj hu
  exact rawAt_removal hν hS r₀ b F hm (hb _) (hj hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run

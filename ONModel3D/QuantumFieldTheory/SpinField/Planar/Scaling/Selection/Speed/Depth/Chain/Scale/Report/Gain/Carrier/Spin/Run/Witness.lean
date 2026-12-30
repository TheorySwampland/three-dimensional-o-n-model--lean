module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run.Condition
import Mathlib.Tactic.Linarith

/-! A witness to the stationary letter packet fixes both
the running channel and its symmetry action. Restore the whole
physical sequence with the unprojected low measurements. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run

open Filter Finset MeasureTheory Reference Stress
open Critical Stress.Fixed Stress.Fixed.Construction Meet
open NonGaussian (betaChi)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Letter.Restart.Symmetry (Group3 bits Adapted Invariant Arranged)
open Selection.Letter.Packet.Field.Symmetry (Compatible)
open Selection.Network.Height.Window (readings synth inner outer)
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
open ContinuousLinearMap (adjoint)
open scoped Classical Topology RealInnerProductSpace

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

variable {v : Model Q Δ m (A × Tag.Bits)} {t₀ : ℝ} {s₀ : Spacing}

local notation "z₀" => (width m:ℝ)^Δ
local notation "K₀" => Lookup.channel ψ f g m z₀ D
local notation "q₁" => Lookup.letters hν S h ψ freq g m z₀ t D L
local notation "P₀" => Lookup.masked hν hS h hψ (Chain.accepted ν g m z₀ t L) freq g m z₀ D L

theorem witness (hp : p ≠ 0) (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (hj : Selection.Letter.Packet.Field.Plane.Vertex.Joint Q) (hm : 8 ≤ width m) (hR : r₀.val < 1/4096)
    (hc : c.val ≤ r₀.val) (hc₁ : c.val ≤ 1)
    (b : OrthonormalBasis I ℝ (low Q Δ q)) (F : I → readings (chamber 0 c))
    (Y : I → readings (remote 0 unit)) (hC : 0 < C)
    (hclose : ‖(adjoint (synth b (Selection.Network.Height.Window.outer v.system ∘ Y))).comp
      (synth b (Selection.Network.Height.Window.inner v.system hc₁ ∘ F))-1‖ ≤ 1/4)
    (hrem : ∀ᶠ j in axis ν S p Q m L,
      let i := width (Chain.radius m L j)
      Removal (Even ν) i (m*i) C η (rawAt hν hS r₀ b F i) (coefAt hν hS r₀ b F Y i))
    (u : Lookup.Joint hν hS h hψ freq δ τ g m z₀ t (1/2) D)
    (ha : Adapted f R φ) (hi : Invariant ψ) (hg : Arranged g)
    (hmargin : ∀ a i, Mask.coefficient m (Tag.menu ψ f) g a i ≠ 0 → Equator.Window.Prediction.gap 0 i+2 ≤ m)
    {B H χ : ℝ} (hD : Lookup.Approximation (Normalize.table ↥(box N) t (Tag.channel e R freq)) B H χ D)
    (hacc : ∀ᶠ i in axis ν S p Q m L, Chain.accepted ν g m z₀ t L i)
    (hjoint : (Meet.Restart.joint hν S p Q s₀).NeBot)
    (wv : Lookup.Witness hν S p s₀ h ψ freq t₀ g t D φ v) :
    ∃ W : Measurement I ν v.K v.U.letter q₁, W.δ = ε ∧ W.η = η ∧ Available W (axis ν S p Q m L) ∧
      Matched W (axis ν S p Q m L) v.q (fixedMatrix v.system hj v.orthogonal hm hc b F Y)
        (Signal.initial v hm hc F) ∧
      ∃ (κ : ℝ) (hκ : 0 < κ), W = layout hν hS v.K v.U.letter q₁ P₀ b F Y r₀ hκ hC ε η := by
  have hm₂ : 2 ≤ m := by unfold width at hm; omega
  have hm₁ : 1 ≤ m := by omega
  have hK : Compatible (bits φ) K₀ := Lookup.Symmetry.kernel ha hi hg hD m z₀
  obtain ⟨κ,hκ,_,hrep⟩ := Table.reported u.rule hD hm₁ L
  let W := layout hν hS v.K v.U.letter q₁ P₀ b F Y r₀ hκ hC ε η
  refine ⟨W,rfl,rfl,?_,?_,κ,hκ,rfl⟩
  · let trial (K : Channel (width m) (A × Tag.Bits)) (β : Group3 →* Equiv.Perm (A × Tag.Bits)) :=
      Available (layout hν hS K β q₁ P₀ b F Y r₀ hκ hC ε η) (axis ν S p Q m L)
    have ht : trial K₀ (bits φ) := by
      intro ι G a K hs
      exact available hm₁ le_rfl hm₂ hmargin u ha hi hK hD.balanced hacc hrep b F Y hκ hC hrem hs
    rw [← wv.channel,← wv.action] at ht
    intro ι G a K hs
    exact ht hs
  have hP : Spin.Joint.Accompanies hν S p Q m L v.W P₀ := by
    intro j hj'
    exact Table.live_square (v := v) hp hQ hjoint hm₁ u.rule hacc wv.channel wv.approach hj'
  have hw' : Contact.Words (axis ν S p Q m L) q₁ v.q := by
    intro S' x
    refine (wv.words L 0 S' x).congr fun n => ?_
    rw [Depth.move,add_zero,Int.toNat_natCast]
  exact matched hν hS v.K v.U.letter q₁ P₀ b F Y hp hw hQ v hj hm hR hc hc₁ hP hw'
    hclose hκ hC ε η

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run

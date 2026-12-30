module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Actual.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Lookup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Support
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table.Restart

/-! Read a full power of the lookup channel on the original sequence of sensors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Actual

open Filter MeasureTheory Critical NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Selection.Network.Eliminate (sampleMesh sampleMesh_val)
open Selection.Network.Eliminate.Origin (Middle)
open Selection.Network.Height (Hidden)
open Selection.Letter.Packet.Field.Radial (System)
open Real (log exp)
open scoped Topology Classical

local notation "Ω" => SpinConfiguration 2

open Reference Carrier
open Recovery.Layer.Match Recovery.Letter
open Recovery.Layer.Band
open Recovery.Letter.Restart.Symmetry (Group3 bits Adapted Invariant Arranged)
open UniqueCFT.Report (Law)
open Carrier.Tier (Route)
open Shape (Physics)

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ C D₀ q : ℝ} {R₀ : Spacing}

theorem reader_steps {A : Type} [Fintype A] [MeasurableSpace A]
    {v r n : ℕ} {ψ : RealTest} {f : Piece.Row v r → RealTest}
    {R : Tag.Vector (Piece.Row v r) → Law A} {e : Tag.Gain} {ε d : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (h : Tag.Fits ν ε f R e d)
    (hψ : Stair.Interior ψ) (ξ : ℝ) (g : ↥(box n) → RealTest) (m : ℕ) (z : ℝ)
    (D : (Tag.Slot (Piece.Row v r) ↥(box n) → ℝ) → Law (A × Tag.Bits))
    (E : ℕ → Prop) (L a k : ℕ) (he : ∀ i, a ≤ i → i < a+(k+1) → E i) :
    let T := Lookup.masked hν hS h hψ E ξ g m z D L
    let hk := Lookup.interior ψ f g m z D
    (T (a+(k+1))).read = (Tree.iterate (Meet.Terminal.rule hk) (T a) k).output.read := by
  intro T hk
  funext σ
  rw [Tree.iterate_read,show Meet.Terminal.rule hk = Lookup.update ψ f g m z D
    from Lookup.rule ψ f g m z D]
  exact Spin.Table.segment_read (hν := hν) (hS := hS) (h := h) (hψ := hψ) (D := D)
    (freq := ξ) (g := g) (m := m) (z := z) E L a (k+1) σ he

end Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end

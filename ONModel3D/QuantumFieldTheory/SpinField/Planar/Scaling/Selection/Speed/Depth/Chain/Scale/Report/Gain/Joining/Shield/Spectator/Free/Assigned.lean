module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Witnessed

/-! Forget the extra observation and protection only after selecting the identical supply for the original assignment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open UniqueCFT.Report (Law)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Critical MeasureTheory NonGaussian Stress Reference
open scoped Classical Topology

namespace Bare.Rooted.Stable.Spatial

variable {κ A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ p d u σ ε : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η : Wide} {w : ℕ} {book : Flow.Mark.Book κ}
    {ψ : RealTest} {i j n : ℕ} {f : Piece.Row i j → RealTest}
    {g : ↥(box n) → RealTest}
    {D : (Tag.Slot (Piece.Row i j) ↥(box n) → ℝ) → Law (A × Tag.Bits)}

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector fixedEigen_finite)

open Chain.Scale.Cap.Physical (Stationary CanChoose)
open Chain.Lookup.Symmetry.Interval.Leg (Evidence)
open Gain.Ladder (tri width_tri)
open Letter.Packet.Field (Model)
open Letter.Period.Magnetic.Short.Free (Fields)
open Equator.Law (dimension)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {p₀ : RealTest}
    {e₀ : Tag.Gain} {R₀ : Tag.Vector (Piece.Row i j) → Law A}
    {ε₀ ε₁ d₂ : ℝ} {c₀ : Spacing} {h : Tag.Fits ν ε₀ f R₀ e₀ d₂}
    {hψ : Stair.Interior ψ} {ρ : Group3 →* Equiv.Perm A}
    {ξ θ₀ δ₀ τ α γ t₀ η₁ : ℝ} {sp : Spectrum Q Δ}
    {P₀ : Calibration.Stationary.Support ψ f g D}
    {T₁ : Reader (A × Tag.Bits)} {hε : 0 < ε}
    {v₀ : Model Q Δ (tri w) (A × Tag.Bits)}



theorem Witnessed.assigned {aux : ℕ → Prop} {s : Stationary v₀}
    {W : Fields s.coordinates (Δ+2*σ)}
    (hw : Witnessed sp P₀ T₁ hε hν S p₀ c₀ h ξ τ t₀ ρ σ s W aux) :
    Assigned sp P₀ T₁ hε hν S p₀ c₀ h ξ τ t₀ ρ σ s W aux := by
  obtain ⟨u,hu,hi,ho,hg⟩ := hw
  refine ⟨u,hu,hi,ho,?_⟩
  intro M L hL p η₀ a b β
  let _ := sp.system.finite p
  obtain ⟨d,hd,P,hP,hfin,n,l,e,q,c,hfree,hc⟩ := hg M L hL L le_rfl
  refine ⟨d,hd,P,hP,hfin,n,l,e,q,c,hfree,?_⟩
  filter_upwards [hc] with j hj
  obtain ⟨h₆,v,t,X,J,hcost,hperiod,hl,hp,_,he,hinv,hpoint,hsp,ha,_,_,_,hfix,hbase,hfamily,_,hs⟩ := hj
  exact ⟨h₆,v,t,X,J,hcost,hperiod,hl,hp,he,hinv,hpoint,hsp,ha,hfix,hbase,hfamily,hs⟩

end Bare.Rooted.Stable.Spatial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end

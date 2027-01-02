module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Quote

/-! Obtain the original table first. Its own quotation sets the transport cost before the widths and channel are selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open UniqueCFT.Report (Law)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Critical MeasureTheory NonGaussian Stress Reference
open scoped Classical Topology
open Precision.Seed.Bare.Rooted
open Precision.Seed.Bare.Rooted.Stable
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector)
open Gain.Ladder (tri width_tri)
open Letter.Packet.Field (Model)
open Letter.Period.Magnetic.Short.Free (Fields)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2200000
set_option maxRecDepth 6144

variable {Q : FieldLaw 2} {Δ : ℝ} {sp : Spectrum Q Δ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {hν : IsFreeBoundaryState betaChi ν} {p₀ : RealTest}
    {w r M : ℕ} {L U C₀ : ℝ}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ψ : RealTest} {i j n : ℕ} {f : Piece.Row i j → RealTest}
    {g : ↥(box n) → RealTest}
    {D : (Tag.Slot (Piece.Row i j) ↥(box n) → ℝ) → Law (A × Tag.Bits)}
    {e₀ : Tag.Gain} {R₀ : Tag.Vector (Piece.Row i j) → Law A}
    {ε₀ d₂ ε ξ τ t₀ σ : ℝ} {c₀ : Spacing} {h : Tag.Fits ν ε₀ f R₀ e₀ d₂}
    {ρ : Group3 →* Equiv.Perm A}
    {P₀ : Calibration.Stationary.Support ψ f g D}
    {T₁ : Reader (A × Tag.Bits)} {hε : 0 < ε}
    {v₀ : Model Q Δ (tri w) (A × Tag.Bits)}
    {s : Chain.Scale.Cap.Physical.Stationary v₀} {W : Fields s.coordinates (Δ+2*σ)}
    {aux : ℕ → Prop}

theorem ArmedFunded.purchase
    (hs : ArmedFunded sp P₀ T₁ hε hν S p₀ c₀ h ξ τ t₀ ρ σ s W aux)
    (M : ℕ) (hL : 4096 ≤ L) (hU : L ≤ U) (q₀ : Quote sp) (j₀ : ℕ) :
    ∃ (C₀ : ℝ) (B : Display hν S p₀ sp s.setup.orthonormalBasis M w L U C₀),
      C₀ = (B.bid q₀).cost ∧ P₀.inner < B.u ∧ P₀.outer < B.u ∧ j₀ ≤ B.j ∧
      FieldFamily B.t B.J W ∧
      ArmedScheduled B.t B.J w σ P₀ ρ T₁ hε
        (fun m => aux m ∧ Anchored B.t B.J hν S p₀ c₀ h ψ ξ τ g t₀ D ρ σ m) := by
  obtain ⟨u,hu,hi,ho,h⟩ := hs
  let _ := sp.system.finite ((M:ℝ)+4)
  obtain ⟨d,hd,P,hP,hP',n,l,e,q,c,hfree,hc⟩ := h M L hL U hU
  let _ := hP'
  obtain ⟨j,⟨h₆,v,t,hfit,hm,hp,hsp,hx⟩,hj⟩ := (hc.and (eventually_ge_atTop j₀)).exists
  let C₀ := (q₀ t d u U).cost
  obtain ⟨X,J,hco,hpw,hl,hpr,hfit',he,hI,_,_,hunit,hN,hpf,hint,hfixed,hb,hf,h₁,_⟩ := hx C₀
  exact ⟨C₀,⟨u,hu,d,hd,(M:ℝ)+4,rfl,P,hP,n,l,e,q,c,hfree,j,h₆,v,t,hfit,hm,hp,hsp,
    X,J,hco,hpw,hl,hpr,hfit',he,hI,hunit,hN,hpf,hint,hfixed,hb⟩,
    rfl,hi,ho,hj,hf,h₁⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end

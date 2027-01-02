module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Chosen.Same
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Period
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote.Issue
import Mathlib.Tactic.NormNum

/-! The auxiliary model can be priced at the eventual working width before paying for the transported table. -/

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

def weakQuote (η : Wide) (σ : ℝ) (q : Quote sp) : Gain.Joining.Seed.Cap.Occupied.Quote.Demand sp :=
  fun t d u A => preWeak t.frame (q t d u A).width η σ

theorem Pairing.settled {B : Display hν S p₀ sp y M w U U C₀}
    (a : Pairing B L) (q : Quote sp) {σ : ℝ} {η : Wide} (hη : 0 < η.val) (hσ : 0 < σ) :
    ∃ μ θ : Wide, 0 < μ.val ∧ μ.val = θ.val/2 ∧ μ.val < θ.val ∧ θ.val ≤ 1/10 ∧
      θ.val < η.val ∧ θ.val < (a.bid q).width.val ∧ Placement.loss B.X.F θ.val ≤ σ ∧
      μ.val = preWeak a.t.frame (a.bid q).width η σ := by
  let t := preWidth a.t.frame (a.bid q).width η σ
  have ht : 0 < t := preWidth_pos _ _ _ _ (a.bid q).positive hη hσ
  have hs : t ≤ 1/10 := preWidth_small ..
  have hu : t ≤ 1 := hs.trans (by norm_num)
  have hl : Placement.loss B.X.F t ≤ σ := by
    rw [loss_same a.t.frame B.X.F a.ratio]
    exact preWidth_loss _ _ _ _ hσ
  exact ⟨⟨t/2,(half_pos ht).le,(half_lt_self ht).le.trans hu⟩,⟨t,ht.le,hu⟩,
    half_pos ht,rfl,half_lt_self ht,hs,preWidth_outer _ _ _ _ hη,
    preWidth_bid _ _ _ _ (a.bid q).positive,hl,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end

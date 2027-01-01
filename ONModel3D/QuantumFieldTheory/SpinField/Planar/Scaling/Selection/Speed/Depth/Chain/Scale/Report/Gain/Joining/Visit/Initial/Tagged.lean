module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Channel

/-! The tagged experiment supplies an analytic alphabet that realizes every admissible moving law and the original one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving

open MeasureTheory Network Network.Flow Finset Metric Critical
open Flow.Slot (Local Mass point)
open Reference (Reader)
open Stress.Shear.Net.Law (memLp_product)
open Packing (Points cube)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {u q d Δ σ : ℝ}
    {μ : FieldLaw 2} {Z : Field 2 → ℝ} {L : Table.Map (Local F u)}
    {g : Layout F u q} {η : Wide} {Y : A → Mass F u} {T : Reader A}

open Letter.Packet.Field (rebase)
open Meet.Restart.Tagged (reader)
open Recovery.Letter
open Speed.Depth.Chain.Scale.Report.Gain.Carrier.Common (HarmonicStart)
open UniqueCFT.Report (Law)
open Uniqueness.Rank.Radial.Wall.Read (gain)

variable [MeasurableSpace A] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {l r : ℕ} {ψ : RealTest} {f : Piece.Row l r → RealTest}
    {R : Tag.Vector (Piece.Row l r) → Law A} {e : Tag.Gain} {ε ξ : ℝ}

theorem tagged (g : Layout F u q) (η : Wide)
    (hσ : 0 < σ) (hΔ : 0 < Δ) (hu : 2*(Δ+2*σ)<3) (hs : Placement.loss F η.val ≤ σ)
    (Q : FieldLaw 2) (c : Spacing) (h : Tag.Fits ν ε f R e d) (hR : HarmonicStart R)
    (hf : ∀ i, Supported q (tests (c.val/gain Q) ψ f i)) (ξ : ℝ) :
    ∃ Y : ℝ → A × Tag.Bits → Mass F u, AnalyticAt ℝ Y Δ ∧
      (∀ d, ∑ a, Y d a = Report.vacuum F u η) ∧ ∀ d, |d-Δ| ≤ σ →
        Certified g η d (Y d) (rebase Q c (reader h ψ ξ)) := by
  obtain ⟨T,n,s,_,rfl⟩ := hR
  obtain ⟨Y,hY,ht,he⟩ := channel g η hσ hΔ hu hs
    (Speed.Depth.Chain.Lookup.marked T n s e ξ) hf
  refine ⟨Y,hY,ht,fun d hd => ⟨ht d,fun μ L Z hz a => ?_⟩⟩
  refine (he d hd μ L Z hz a).trans (integral_congr_ae (.of_forall fun ω => ?_))
  have hh : (fun i => ω (tests (c.val/gain Q) ψ f i)) =
      Meet.Restart.Vector.read (Tag.tests ψ f) ((c.val/gain Q) • ω) := by
    funext i
    rw [tests,map_smul]
    rfl
  dsimp only [output]
  rw [hh]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving
end

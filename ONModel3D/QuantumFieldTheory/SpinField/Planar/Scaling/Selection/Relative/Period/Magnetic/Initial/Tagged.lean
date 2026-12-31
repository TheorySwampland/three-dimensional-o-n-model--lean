module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Harmonic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Common.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Rebase.Reader

/-! The actual initial tagged reader has a finite trigonometric expansion
in one strict subcell. Changing magnetic unit rescales the tests and
leaves the subcell unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial

open MeasureTheory Network Network.Flow Finset Critical Metric
open Slot (Mass)
open Reference (Reader)
open Letter.Packet.Field (rebase)
open Meet.Restart.Tagged (reader)
open Recovery.Letter
open Speed.Depth.Chain.Scale.Report.Gain.Carrier.Common (HarmonicStart)
open UniqueCFT.Report (Law)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {u q d Δ σ : ℝ}

/-- A common representation for all compatible exterior pairings. -/
structure Represents (g : Layout F u q) (η : Wide) (d : ℝ) (Y : A → Mass F u)
    (T : Reader A) : Prop where
  total : ∑ a, Y a = Report.vacuum F u η
  pair : ∀ μ L Z, Exterior g η d μ L Z → ∀ a,
    N.eval _ (Y a) L = ∫ ω, (T.law ω).mass a * Z ω ∂μ.toMeasure

variable [MeasurableSpace A] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {l r : ℕ} {ψ : RealTest} {f : Piece.Row l r → RealTest}
    {R : Tag.Vector (Piece.Row l r) → Law A} {e : Tag.Gain} {ε ξ : ℝ}

def tests (t : ℝ) (ψ : RealTest) (f : Piece.Row l r → RealTest)
    (i : Option (Piece.Row l r) × Fin 2) : SpinTest 2 :=
  t • componentTest (N := 2) i.2 (Tag.tests ψ f i.1)

theorem test_support (h : Tag.Fits ν ε f R e d) (hψ : ∀ x, 1/4 ≤ ‖x‖ → ψ x = 0) :
    ∃ b ∈ Set.Ioo (0:ℝ) (1/2), ∀ t i, Supported b (tests t ψ f i) := by
  obtain ⟨b,hb,hs⟩ := Speed.Depth.Chain.Lookup.support h hψ
    (g := fun _ : Empty => (0 : RealTest)) (fun i => i.elim)
  refine ⟨b,hb,fun t i => closure_minimal (fun x hx => ?_) isClosed_closedBall⟩
  rw [mem_closedBall_zero_iff]
  by_contra! hn
  have hz : Tag.tests ψ f i.1 x = 0 := hs (.inl i) x hn
  apply hx
  change t • componentTest (N := 2) i.2 (Tag.tests ψ f i.1) x = 0
  erw [componentTest_apply (N := 2) i.2 (Tag.tests ψ f i.1) x,hz,zero_smul,smul_zero]

theorem tagged (g : Layout F u q) (η : Wide)
    (hσ : 0 < σ) (hΔ : 0 < Δ) (hu : 2*(Δ+2*σ)<3) (hs : Placement.loss F η.val ≤ σ)
    (Q : FieldLaw 2) (c : Spacing) (h : Tag.Fits ν ε f R e d) (hR : HarmonicStart R)
    (hf : ∀ i, Supported q (tests (c.val/gain Q) ψ f i)) (ξ : ℝ) :
    ∃ Y : ℝ → A × Tag.Bits → Mass F u, AnalyticAt ℝ Y Δ ∧
      (∀ d, ∑ a, Y d a = Report.vacuum F u η) ∧ ∀ d, |d-Δ| ≤ σ →
        Represents g η d (Y d) (rebase Q c (reader h ψ ξ)) := by
  obtain ⟨T,n,s,_,rfl⟩ := hR
  obtain ⟨Y,hY,ht,he⟩ := g.channel η hσ hΔ hu hs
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial
end

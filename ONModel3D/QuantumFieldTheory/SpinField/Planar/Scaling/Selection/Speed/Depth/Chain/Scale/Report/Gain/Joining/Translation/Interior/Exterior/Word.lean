module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Exchange

/-! The exact units of a low template are a fixed linear factor. The pulse therefore has the same sixth-power decay as its volume source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Selection.Letter.Period.Magnetic Selection.Letter.Period.Magnetic.Insertion
open Selection.Return.Local Selection.Return.Local.Response
open Letter.Period.Magnetic.Axis Letter.Period.Magnetic.Axis.Mixed
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic.Short (Cloud locations)
open Letter.Period.Magnetic.Short.Free (Fields)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open QFTInfra.Foundation (Point)
open Acceleration.Start.Conformal (active active_rule active_continuous prepend jetContinuousMul)
open scoped Classical Topology

attribute [local instance] jetGroup jetSpace jetComplete jetContinuousMul

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r n q M : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {he : Outer v} {z : Level s he 3} (p : Projection z) (w : Letter.Period.Neutral s)
    {α : ℝ} (U : Fields a α) {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}
    {u : Fin r → Jet ℂ n} (hu : Moves a M w ψ u) (hc : U.seed.Cubic)
    (hl : Laws p w U.spectrum U.seed U.ratio (Selection.Return.Local.Response.lower a M ψ))

set_option maxHeartbeats 1700000
set_option maxRecDepth 4096

include hu hc hl

open Network Network.Flow
local notation "K₀" => density p w U ψ u
local notation "Φ" => Selection.Return.Local.Pair.jetRead a M
  (Selection.Return.Local.Response.lower a M ψ)

theorem word_decay {O : Flow.Family} (ho : Flow.Mark.Interior O)
    (μ : Module.Dual ℝ (Jet ℂ n)) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ y : Point 2, R ≤ QFTInfra.Foundation.radius y →
      |μ (Insertion.Chain.pulse K₀ y (Flow.Mark.word (Jet ℂ n) O))| ≤
        C * (QFTInfra.Foundation.radius y)⁻¹ ^ 6 := by
  let f := times (Φ (Short.Cubic.factor M U O))
  obtain ⟨R,C,hR,hC,h⟩ := source_decay p w U hu hc hl (colorAt O) (locations O)
    ho.2 (μ.comp f.toLinearMap)
  obtain ⟨B,hB⟩ := (Set.finite_range (fun i => QFTInfra.Foundation.radius (locations O i))).bddAbove
  refine ⟨max R (B+1),C,hR.trans (le_max_left ..),hC,fun y hy => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hy
  have he (i) : locations O i ≠ y := by
    intro hi
    have ht : QFTInfra.Foundation.radius y ≤ B := hB ⟨i,congrArg _ hi⟩
    exact (lt_add_one B).not_ge (h₂.trans ht)
  rw [Insertion.Chain.pulse_word K₀
    (fun {_ _} h => Letter.Period.Magnetic.Recovery.Local.Word.exchange p w U ψ u h) y ho he]
  exact h y h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end

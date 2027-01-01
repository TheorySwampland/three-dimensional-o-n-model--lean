module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Generator.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Entry

/-! A normal real test with separate low-complexity and exterior
estimates suffices for the entire coefficient recursion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open UniqueCFT.Report (Law)
open Pairing (Two exponent)
open Real (exp)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site} {k l n : ℕ}
    {D : Record F W η θ B X} {T : Reading W} {δ r : ℝ}
    {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {c t : ℝ} {g : (I → Z) → ℝ}

omit [IsProbabilityMeasure μ] in
theorem seed_decoupled (D : Record F W η θ B X) {a : Wide}
    (ha : η.val < a.val) (hb : a.val < θ.val) (f : Table.Map W) (hn : D.Natural) (hc : 0 < c)
    (hs : ∀ w, Two F a c μ Q g (D.used w) (D.graph w)
      (Slot.price F η.val (D.graph w) * f w))
    (he : ∀ w, D.used w = 0 → D.graph w = empty →
      Slot.price F η.val (D.graph w) * f w = ∫ ω, (Law.array (Q ω)).mean g ∂μ) :
    (D.tighten ha hb).Decoupled (D.evolution (D.seed f)) c μ Q g := by
  obtain ⟨h₁,h₂⟩ := D.generated ha hb _ hn (D.seed_matches f)
  have hv (w : W) :
      Slot.price F a.val ((D.tighten ha hb).graph w) * D.evolution (D.seed f) a 0 w =
        Slot.price F η.val (D.graph w) * f w := by
    rw [evolution,jet]
    exact D.seed_price _ _ ha.le _
  refine ⟨η.nonneg.trans_lt ha,hc,h₁,h₂,fun w => ?_,fun w h h' => ?_⟩
  · rw [hv]
    exact hs w
  rw [hv]
  exact he w h h'

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end

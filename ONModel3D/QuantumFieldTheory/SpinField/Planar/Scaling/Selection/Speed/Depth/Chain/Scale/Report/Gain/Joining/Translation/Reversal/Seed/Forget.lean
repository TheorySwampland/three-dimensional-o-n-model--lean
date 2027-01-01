module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Interval

/-! Forgetting activity labels preserves the signal. This applies to a forward record with a different cost bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical Topology

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Acceleration.Start (Channel damp damp_bound width_lower width_upper width_zero price_damp)
open Slot (price price_pos)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a b c : Wide} {B : ℝ} {X : Finset Site} {n k m j l : ℕ}
    (D : Record F W η θ B X)

variable {V : Type} [MeasurableSpace V] {C : ℝ} (E : Record F V η θ C X)
    (π : W → V)

structure Forgets : Prop where
  measurable : Measurable π
  graph : ∀ w, D.graph w = E.graph (π w)
  used : ∀ w, D.used w = E.used (π w)
  run : ∀ a i w f, N.eval W (D.run a i w) (N.pre π measurable f) =
    N.eval V (E.run a i (π w)) f

namespace Forgets

variable {D E π} (h : Forgets D E π) {T : Reading V}

def pull (T : Reading V) : Reading W := fun a i => N.pre π h.measurable (T a i)

theorem scaled (hs : E.Scaled T) : D.Scaled (h.pull T) := by
  refine ⟨fun a b ha hab hb j w => ?_⟩
  simp only [pull,N.pre_apply,h.graph]
  exact hs.scale a b ha hab hb j (π w)

theorem velocity (hs : E.Velocity T) : D.Velocity (h.pull T) := by
  intro a ha hb j w
  simp only [pull,N.pre_apply,h.run]
  exact hs a ha hb j (π w)

include h in
theorem portion (ha : η.val ≤ a.val) (hab : a.val < b.val) (hb : b.val ≤ θ.val) :
    Forgets (D.portion ha hab hb) (E.portion ha hab hb) π :=
  ⟨h.measurable,h.graph,h.used,h.run⟩

open UniqueCFT.Report (Law)
variable {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} {Q : Ω → I → Law Z} {c₀ : ℝ} {g : (I → Z) → ℝ}

theorem decoupled (hs : E.Decoupled T c₀ μ Q g) :
    D.Decoupled (h.pull T) c₀ μ Q g := by
  refine ⟨hs.width,hs.positive,h.scaled hs.scaled,h.velocity hs.velocity,
    fun w => ?_,fun w hu hg => ?_⟩
  · rw [pull,N.pre_apply,h.used,h.graph]
    exact hs.bounds _
  rw [pull,N.pre_apply,h.graph]
  exact hs.initial _ ((h.used w).symm.trans hu) ((h.graph w).symm.trans hg)

end Forgets

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end

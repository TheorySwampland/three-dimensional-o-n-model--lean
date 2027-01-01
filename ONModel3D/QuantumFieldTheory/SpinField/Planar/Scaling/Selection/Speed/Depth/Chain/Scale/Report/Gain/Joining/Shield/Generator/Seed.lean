module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Generator.Test

/-! Start the whole analytic reading with a single bounded table
at the reserved width. Neither a derivative table nor a family of
readings at different widths is an input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site} (D : Record F W η θ B X)

def seed (f : Table.Map W) (a : Wide) : Table.Map W :=
  Table.ofBound (fun w => damp F (max 0 (a.val-η.val)) (D.graph w) * f w)
    (((measurable_damp _ _).comp D.measured).mul (Table.measurable f)) ‖f‖
    (fun w => by
      rw [norm_mul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (damp_bound F (le_max_left _ _) _)).trans (Table.norm_eval_le f w))

theorem seed_price (f : Table.Map W) (a : Wide) (ha : η.val ≤ a.val) (w : W) :
    Slot.price F a.val (D.graph w) * D.seed f a w =
      Slot.price F η.val (D.graph w) * f w := by
  simp only [seed,Table.ofBound_apply,max_eq_right (sub_nonneg.mpr ha),← mul_assoc,
    price_damp,sub_sub_cancel]

theorem seed_matches (f : Table.Map W) : D.Matches (D.seed f) := by
  intro a b ha hab _
  apply (D.scale_iff _ _).mpr
  intro w
  rw [seed_price _ _ _ ha.le,seed_price _ _ _ (ha.le.trans hab)]

open UniqueCFT.Report (Law)
open Acceleration.Support (Carrier)
open Pairing (Realized)

variable {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} {Q : Ω → I → Law Z}
    {c : ℝ} {g : (I → Z) → ℝ}

theorem seed_test {a : Wide} (ha : η.val < a.val) (hb : a.val < θ.val)
    (f : Table.Map W) (hn : D.Natural) (hc : 0 < c)
    (hs : ∀ w, ∃ u r : ℝ, u ≤ 2 ∧ Carrier F u r X (D.graph w))
    (he : ∀ w, Realized F a c μ Q g (D.used w) (fun _ : Fin 1 => D.graph w)
      (Slot.price F η.val (D.graph w) * f w)) :
    (D.tighten ha hb).Test (D.evolution (D.seed f)) c μ Q g := by
  exact D.generated_test ha hb _ hn (D.seed_matches f) hc hs
    (fun w => by rw [D.seed_price _ _ ha.le]; exact he w)

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end

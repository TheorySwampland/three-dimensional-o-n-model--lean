module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Terminal

/-! Normalize the physical zero-order value into one bounded
measurable table. Neither activated posterior probabilities nor a
second list of graph representatives enter the normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open MeasureTheory Network Network.Flow
open Finset
open Frontier.Letter
open Frontier.Letter.Pairing (Realized identityLayout single_price family_eq)
open Acceleration.Support (Carrier Fiber)
open UniqueCFT.Report (Law)
open scoped Classical

variable {κ Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] [Fintype Z]
    {F : Frame κ} {μ : Measure Ω} {Q : Ω → I → Law Z} {g : (I → Z) → ℝ}
    {η a θ : Wide} {c u r y : ℝ} {n l : ℕ} {w : Flow.Family} {X : Finset Site}

variable {W : Type} [MeasurableSpace W] {B : ℝ}
    (D : Activation.Record F W η θ B X)
    (v : W → ℝ) (hv : Measurable v)
    (hs : ∀ x, ∃ u r : ℝ, u ≤ 2 ∧ Acceleration.Support.Carrier F u r X (D.graph x))
    (hg : ∀ z, g z ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ x, Realized F η c μ Q g (D.used x) (fun _ : Fin 1 => D.graph x) (v x))

include hs hg he in
theorem table_bound (x : W) :
    ‖v x / Slot.price F η.val (D.graph x)‖ ≤ (1:ℝ) := by
  obtain ⟨u,r,hu,hw⟩ := hs x
  have hp := Slot.price_pos F η.val (D.graph x)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
  exact graph_bound hu hw (fun z => (abs_of_nonneg (hg z).1).trans_le (hg z).2) (he x)

def table (hv : Measurable v)
    (hs : ∀ x, ∃ u r : ℝ, u ≤ 2 ∧ Acceleration.Support.Carrier F u r X (D.graph x))
    (hg : ∀ z, g z ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ x, Realized F η c μ Q g (D.used x) (fun _ : Fin 1 => D.graph x) (v x)) :
    Table.Map W :=
  Table.ofBound (fun x => v x / Slot.price F η.val (D.graph x))
    (hv.div ((Slot.measurable_price F η.val).comp D.measured))
    1 (table_bound D v hs hg he)

theorem table_price (x : W) :
    Slot.price F η.val (D.graph x) * table D v hv hs hg he x = v x := by
  rw [table,Table.ofBound_apply,mul_div_cancel₀ _ (Slot.price_pos ..).ne']

theorem ready (ha : η.val ≤ a.val) (x : W) :
    Realized F a c μ Q g (D.used x) (fun _ : Fin 1 => D.graph x)
      (Slot.price F η.val (D.graph x) * table D v hv hs hg he x) := by
  rw [table_price]
  exact widen ha (he x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end

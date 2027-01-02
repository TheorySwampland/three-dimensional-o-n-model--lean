module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Free
import Mathlib.Tactic.FieldSimp

/-! Submultiplicative graph prices leave a contraction after either order of insertion. Only widths covered by the stored letter are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Network Network.Flow Filter MeasureTheory Set
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start.Transfer
open Acceleration.Start (damp damp_bound price_damp)
open Acceleration.Support (Carrier Fiber Space joined)
open scoped Classical Topology NNReal

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X : Finset Site}
    {i : Site} {a a' θ χ : Wide} {w z : Flow.Family} {first : Bool}

variable {P : Type} [MeasurableSpace P]

def fraction (F : Frame κ) (first : Bool) (χ a : Wide) (w z : Flow.Family) : ℝ :=
  if a.val ≤ χ.val then
    permit F w z * (Slot.price F a.val (blend first w z) /
      (Slot.price F a.val w * Slot.price F χ.val z))
  else 0

theorem fraction_measurable (F : Frame κ) (first : Bool) (χ : Wide)
    {d : P → Wide} {f g : P → Flow.Family} (hd : Measurable d)
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun p => fraction F first χ (d p) (f p) (g p) :=
  Measurable.ite (measurableSet_le (Wide.measurable_val.comp hd) measurable_const)
    (((measurable_permit F).comp (hf.prodMk hg)).mul
      ((price_meas F false hd ((measurable_blend first).comp (hf.prodMk hg))).div
        ((price_meas F false hd hf).mul (price_meas F false measurable_const hg)))) measurable_const

theorem fraction_bound (F : Frame κ) (first : Bool) (χ a : Wide) (w z : Flow.Family) :
    |fraction F first χ a w z| ≤ 1 := by
  by_cases ha : a.val ≤ χ.val
  · rw [fraction,ite_eq_left ha,permit]
    split
    · rw [one_mul,abs_of_pos (div_pos (Slot.price_pos ..) (mul_pos
        (Slot.price_pos ..) (Slot.price_pos ..)))]
      exact div_le_one_of_le₀ (price_blend ha)
        (mul_pos (Slot.price_pos ..) (Slot.price_pos ..)).le
    rw [zero_mul,abs_zero]; exact zero_le_one
  rw [fraction,ite_eq_right ha,abs_zero]
  exact zero_le_one

theorem fraction_exact (ha : a.val ≤ χ.val) (s : ℝ) :
    Slot.price F a.val w * (fraction F first χ a w z * s) =
      permit F w z * (Slot.price F a.val (blend first w z) * s / Slot.price F χ.val z) := by
  rw [fraction,ite_eq_left ha]
  have hp := Slot.price_pos F a.val w
  have hq := Slot.price_pos F χ.val z
  field_simp

theorem fraction_agree {f g : Table.Map Flow.Family}
    (hw : Carrier F u r X w) (hz : Carrier F u r X z)
    (hh : a = a' ∨ (a.val ≤ χ.val ∧ a'.val ≤ χ.val))
    (he : ∀ t, Carrier F u r X t → Slot.price F a.val t * f t = Slot.price F a'.val t * g t) :
    Slot.price F a.val w * (fraction F first χ a w z * f (blend first w z)) =
    Slot.price F a'.val w * (fraction F first χ a' w z * g (blend first w z)) := by
  by_cases hd : a.val ≤ χ.val
  · have hd' : a'.val ≤ χ.val := hh.elim (fun h => h ▸ hd) And.right
    rw [fraction_exact hd,fraction_exact hd',permit]
    split
    · rw [he _ (carrier_blend hw hz ‹_›)]
    rw [zero_mul,zero_mul]
  have hd' : ¬ a'.val ≤ χ.val := hh.elim (fun h => h ▸ hd) (fun h => False.elim (hd h.1))
  rw [fraction,fraction,ite_eq_right hd,ite_eq_right hd',zero_mul,zero_mul,mul_zero,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end

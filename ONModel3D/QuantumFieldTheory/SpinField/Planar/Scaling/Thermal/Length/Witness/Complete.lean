module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness.Damage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness.Screen

/-! At least half of an ordinary witness survives the terminal
loss test. No terminal copy or field vertex is present in this
statement. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness

open Arrival NonGaussian.Bridge
open Packing (density density_pos)

variable {β : Band} {A : ℝ} {N L i : ℕ} (w : Witness β A N L i)

theorem complete (hL : 3 ≤ L) (hA : 0 < A) :
    (visit w.base w.q w.a w.b (cube w.z (2^i))).toReal <
      2 * (screen w.base w.q w.a w.b (cube w.z (2^i)) w.loss
        (2 * (density β i / A * (w.window.card:ℝ)^2))).toReal := by
  have hd := density_pos (in_band β.property) i
  have ht := w.card_pos
  let u := density β i / A * (w.window.card:ℝ)^2
  have hu : 0 < u := by unfold u; positivity
  have hc : Continuous w.loss := Weak.Loss.damage_continuous ..
  have hm := screen_bound w.base w.clear.nonneg hc (fun _ h => Weak.Loss.damage_nonneg _ _ _ _ h)
    (show 0 < 2 * u by positivity) w.a w.b (cube w.z (2^i))
  have hl : Chain.see w.base w.q w.a w.b w.loss / (2*u) <
      (visit w.base w.q w.a w.b (cube w.z (2^i))).toReal / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    exact (w.low_loss hL hA).trans_eq (by unfold u; ring)
  linarith only [hm,hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness

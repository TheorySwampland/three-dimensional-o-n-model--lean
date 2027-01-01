module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Velocity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pair a seed of any fixed grade with a reading. The estimate at
zero order is needed only at the narrow width. Repeated activation
changes the radius by the reciprocal of the private floor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site} {k l n : ℕ}

variable {D : Record F W η θ B X} {T : Record.Reading W} {δ b : ℝ}

namespace Record

theorem Scaled.cost (hs : D.Scaled T) {a : Wide}
    (ha : η.val ≤ a.val) (ha' : a.val ≤ θ.val) (w : W)
    (h : |Slot.price F η.val (D.graph w) * T η 0 w| ≤
      b * Slot.price F η.val (D.graph w)) :
    |T a 0 w| ≤ b := by
  have hp := Slot.price_pos F η.val (D.graph w)
  rw [abs_mul,abs_of_pos hp,mul_comm b] at h
  have ht := le_of_mul_le_mul_left h hp
  have he : T a 0 w = damp F (a.val-η.val) (D.graph w) * T η 0 w := by
    apply mul_left_cancel₀ (Slot.price_pos F a.val (D.graph w)).ne'
    rw [← mul_assoc,price_damp,sub_sub_cancel,hs.scale η a le_rfl ha ha']
  rw [he,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (damp_bound F (sub_nonneg.mpr ha) _)).trans ht

def charge (B δ : ℝ) (η θ : Wide) :=
  δ⁻¹ * (4 * Acceleration.Start.factor B (θ.val-η.val))

theorem forward (hd : 0 < δ) (hu : δ ≤ 1) (hb : 0 ≤ b)
    (hs : D.Scaled T) (hv : D.Velocity T)
    (ht : ∀ w, |Slot.price F η.val (D.graph w) * T η 0 w| ≤
      b * (δ⁻¹)^(D.used w) * Slot.price F η.val (D.graph w))
    (x : N W) (hx : x ∈ grade D.used l) (hn : X.card ≤ n) (k : ℕ) :
    |N.eval W x (T θ k)| ≤ b * (δ⁻¹)^l * ‖x‖ * coefficient (charge B δ η θ) n k := by
  have hr : (D.operation (n+k)).Paired k (D.evaluate T (n+k)) := by
    have h := D.paired hs hv (n+k)
    exact ⟨fun j hj => h.relax j (by omega),fun j hj => h.insert j (by omega)⟩
  have he := price hr (D.operation_expense (n := n+k) (by omega))
    (D.operation_local _) x hx (B := b * (δ⁻¹)^(l+k)) (by positivity)
  have hm : ∀ y ∈ grade D.used (l+k), |D.evaluate T (n+k) k 0 y| ≤
      b * (δ⁻¹)^(l+k) * ‖y‖ := by
    intro y hy
    exact graded hy (by positivity)
      (fun w hw => (hs.cost (width_lower D.room _ _) (width_upper D.room _ _) w (ht w)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ((one_le_inv₀ hd).mpr hu) hw) hb))
  have hh := he hm
  have heq : D.evaluate T (n+k) 0 k x = N.eval W x (T θ k) := by
    change N.eval _ x (T (Acceleration.Start.width D.room (max (n+k) X.card) 0) k) = _
    rw [width_zero]
  rw [heq] at hh
  refine hh.trans_eq ?_
  rw [charge,coefficient,coefficient,pow_add,mul_assoc δ⁻¹,mul_pow δ⁻¹]
  ring

end Record

end Activation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end

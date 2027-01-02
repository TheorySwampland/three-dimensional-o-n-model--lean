module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin.Price
import Mathlib.Tactic.Linarith

/-! Pay the velocity row with the original local price, uniformly in a freely chosen sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin

open Network Network.Flow
open scoped Classical Topology

variable {κ P : Type} [MeasurableSpace P] {F G : Frame κ} {o : F.Tables}
    {W : Flow.Family → ℝ} {t : Grade.Gain F o} {V : F.Quantity o P}
    {n : P → ℕ} {d : ℕ}

open Finset

theorem charged (hr : G.ratio.val = F.ratio.val) (hc : t.a*F.cost ≤ G.cost)
    (hf : Fit F) (h : t.Lift V n) (hs : Steady F.cost F.period_pos o W)
    (p : Flow.Family → Flow.Sphere → Fin d → P)
    (hn : ∀ w q i, n (p w q i) = Grade.amount F.ratio.val w)
    (hp : ∀ w q i, V.weight.amp (p w q i) = F.diagram.amp (pad w q))
    (v : Fin d → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Flow.Family) (q : Flow.Sphere) (a : Wide),
      Legal F.protect F.ratio.val w.2 →
      ‖∑ i, v i * V.form W (p w q i)‖ ≤ C * Slot.price G a.val w / Transfer.amount t.a w := by
  obtain ⟨B,hB,h₁⟩ := lifted h hs
  refine ⟨(∑ i, ‖v i‖) * (B * F.cost),
    mul_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (mul_nonneg hB F.cost_pos.le),
    fun w q a hw => ?_⟩
  have h₂ := padded hr hc a w q
  have h₃ (i : Fin d) : ‖V.form W (p w q i)‖ ≤
      B * F.cost * Slot.price G a.val w / Transfer.amount t.a w := by
    have hh := h₁ (p w q i)
    rw [hn,Grade.amount_eq hf.one (Grade.Gain.large F) hw,hp] at hh
    rw [Real.norm_eq_abs,le_div_iff₀ (show 0 < Transfer.amount t.a w from
      pow_pos (one_pos.trans_le t.one) _)]
    apply le_of_mul_le_mul_left _ (pow_pos (one_pos.trans_le t.one) (Grade.total w))
    calc
      _ = Transfer.amount t.a w * (t.a^Grade.total w * |V.form W (p w q i)|) := by ring
      _ ≤ Transfer.amount t.a w * (B * F.diagram.amp (pad w q)) :=
        mul_le_mul_of_nonneg_left hh (pow_pos (one_pos.trans_le t.one) _).le
      _ = B * (Transfer.amount t.a w * F.diagram.amp (pad w q)) := by ring
      _ ≤ B * (t.a^Grade.total w * F.cost * Slot.price G a.val w) :=
        mul_le_mul_of_nonneg_left h₂ hB
      _ = _ := by ring
  refine (norm_sum_le _ _).trans ?_
  rw [mul_assoc,mul_div_assoc,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h₃ i) (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin
end

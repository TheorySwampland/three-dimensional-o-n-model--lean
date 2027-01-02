module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Drop
import Mathlib.Tactic.Ring

/-! Evaluate the lifted form at zero width and pay for a free enclosing sphere without charging any logarithm of its radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin

open Network Network.Flow
open scoped Classical Topology

variable {κ P : Type} [MeasurableSpace P] {F G : Frame κ} {o : F.Tables}
    {W : Flow.Family → ℝ} {t : Grade.Gain F o} {V : F.Quantity o P}
    {n : P → ℕ} {d : ℕ}

theorem lifted (h : t.Lift V n) (hs : Steady F.cost F.period_pos o W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, t.a^(n p)*|V.form W p| ≤ C*V.weight.amp p := by
  obtain ⟨U,hu,hv⟩ := h
  refine ⟨‖U.map t.sheet‖,norm_nonneg _,fun p => ?_⟩
  let a : Wide := ⟨0,le_rfl,zero_le_one⟩
  have hh := U.eval.self_of_nhds a p
  rw [hu,t.steady hs a,hv W p (Set.mem_univ p),Weight.level,show a.val = 0 from rfl,
    zero_mul,Real.exp_zero,mul_one] at hh
  have hc := Table.norm_eval_le (U.map t.sheet) (a,p)
  rw [Real.norm_eq_abs] at hc
  have ha := pow_pos (one_pos.trans_le t.one) (n p)
  rw [← abs_of_pos ha,← abs_mul,← hh,abs_mul,abs_of_pos (V.weight.pos p)]
  exact mul_le_mul_of_nonneg_right hc (V.weight.pos p).le

theorem padded (hr : G.ratio.val = F.ratio.val) (hc : t.a*F.cost ≤ G.cost)
    (a : Wide) (w : Flow.Family) (q : Flow.Sphere) :
    Transfer.amount t.a w * F.diagram.amp (pad w q) ≤
      t.a^Grade.total w * F.cost * Slot.price G a.val w := by
  have ht := one_pos.trans_le t.one
  have he := Real.one_le_exp_iff.mpr (mul_nonneg a.nonneg (cost_nonneg G w))
  have hm := pow_pos (markPrice_pos F.ratio.property) (count w.2)
  have hw := pow_le_pow_right₀ t.one (Grade.count_le w)
  change t.a^count w.2 * (F.cost^(pad w q).1 * markPrice F.ratio.val^count (pad w q).2) ≤ _
  rw [Room.count_pad,pad_size,pow_succ,Slot.price,hr]
  calc
    _ ≤ t.a^(Grade.total w + w.1) *
        (F.cost^w.1 * F.cost * markPrice F.ratio.val ^ count w.2) :=
      mul_le_mul_of_nonneg_right hw
        (mul_nonneg (mul_nonneg (pow_nonneg F.cost_pos.le _) F.cost_pos.le) hm.le)
    _ = t.a^Grade.total w * F.cost *
        ((t.a*F.cost)^w.1 * markPrice F.ratio.val ^ count w.2) := by
      rw [pow_add,mul_pow]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_pos (pow_pos ht _) F.cost_pos).le
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_pos ht F.cost_pos).le hc _) hm.le).trans
          (le_mul_of_one_le_right (mul_pos (pow_pos G.cost_pos _) hm).le he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin
end

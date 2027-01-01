module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Slice

/-! A positive gap of widths pays for a small upward change of mark price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open Table (Map)
open Letter.Period.Magnetic.Germ (sample)
open Letter.Period.Magnetic.Print (scaled)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)

variable {κ : Type} {F : Frame κ} {o : F.Tables} {V : Family → ℝ}
    (t : Gain F o) (μ θ : Wide) (h : Real.log t.a ≤ θ.val - μ.val)

theorem price_size (F : Frame κ) (i : F.Tone) : (total i.val.val : ℝ) ≤ F.size i :=
  (Nat.cast_le.mpr (total_le_count i.val.val)).trans
    ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (Room.item_expense F.ratio.val i.val.val))

include h in
theorem price_le (i : F.Tone) :
    |t.a ^ total i.val.val * Real.exp (-(θ.val - μ.val) * F.size i)| ≤ 1 := by
  have hp := pow_pos (zero_lt_one.trans_le t.one) (total i.val.val)
  rw [abs_of_pos (mul_pos hp (Real.exp_pos _)),← Real.exp_log hp,
    Real.log_pow,← Real.exp_add,Real.exp_le_one_iff,neg_mul,← sub_eq_add_neg,sub_nonpos,
    mul_comm _ (Real.log t.a)]
  exact mul_le_mul h (price_size F i) (Nat.cast_nonneg _) ((Real.log_nonneg t.one).trans h)

def upgrade (h : Real.log t.a ≤ θ.val - μ.val) : Map F.Tone →L[ℝ] Map F.Tone :=
  pullback id measurable_id
    (fun i => t.a^total i.val.val * Real.exp (-(θ.val - μ.val) * F.size i))
    (((measurable_from_nat (f := fun n : ℕ => t.a^n)).comp
      (measurable_total.comp (measurable_subtypeVal.comp measurable_subtypeVal))).mul
      ((measurable_const.mul F.measurable_tone).exp)) zero_le_one (t.price_le μ θ h)

theorem upgrade_apply (x : Map F.Tone) (i : F.Tone) :
    t.upgrade μ θ h x i = t.a ^ total i.val.val * F.widen μ.val θ.val x i := by
  have hw := sub_nonneg.mp ((Real.log_nonneg t.one).trans h)
  rw [Frame.widen,Table.relax_apply_of_le _ _ _ hw,← mul_assoc]
  rfl

theorem upgrade_down (x : Map F.Tone) :
    t.down (t.upgrade μ θ h x) = F.widen μ.val θ.val x := by
  ext i
  rw [down_apply,upgrade_apply,← mul_assoc,inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ (zero_lt_one.trans_le t.one).ne'),one_mul]

theorem upgrade_base (hv : Steady F.cost F.period_pos o V) :
    t.upgrade μ θ h (F.slice o μ.width) = F.slice t.sheet θ.width := by
  apply t.down_injective
  rw [upgrade_down,down_slice,F.slice_widen hv μ θ (sub_nonneg.mp ((Real.log_nonneg t.one).trans h))]

variable {r M : ℕ} {Z : Fin r → MvPowerSeries (Fin r) ℝ}
    {X : Family → MvPowerSeries (Fin r) ℝ} {x : (Fin r → ℝ) → Map F.Tone}

theorem upgrade_sample (hx : AnalyticAt ℝ x 0)
    (hs : ∀ i, sample Z M (fun z => x z i) = reduce Z M (scaled F X μ.val i)) (i : F.Tone) :
    sample Z M (fun z => t.upgrade μ θ h (x z) i) = reduce Z M (scaled F (t.raised X) θ.val i) := by
  have hw := sub_nonneg.mp ((Real.log_nonneg t.one).trans h)
  have ha : AnalyticAt ℝ (fun z => F.widen μ.val θ.val (x z) i) 0 :=
    ((Table.eval i).analyticAt _).comp (((F.widen _ _).analyticAt _).comp hx)
  simp only [upgrade_apply]
  rw [sample_scalar Z M _ ha,scaled_raised,map_smul]
  exact congrArg (t.a ^ total i.val.val • ·) (Joint.Arc.larger hx hw hs i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain
end

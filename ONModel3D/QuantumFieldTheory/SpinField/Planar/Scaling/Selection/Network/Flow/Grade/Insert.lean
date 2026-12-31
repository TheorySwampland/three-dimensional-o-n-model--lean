module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Disjoint

/-! Adding an arm preserves the entire price gain of the original family. The same holds in the product term in the connected insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open MeasureTheory Set

variable {κ P Q : Type} [MeasurableSpace P] [MeasurableSpace Q]
    {F : Frame κ} {o : F.Tables} (t : Gain F o) {r : ℕ}

theorem large (F : Frame κ) : 1 < F.ratio.val := one_lt_pow₀ F.period_gt F.long_pos

theorem read_le {σ : P → Family} (hσ : Measurable σ)
    {m : P → ℕ} (hm : Measurable m) (h : ∀ p, m p ≤ amount F.ratio.val (σ p)) :
    t.Lift (F.read o σ hσ) m :=
  (t.read σ hσ).lower (measurable_total.comp hσ) hm fun p _ =>
    (h p).trans (amount_le (large F) _)

theorem read_amount {σ : P → Family} (hσ : Measurable σ) :
    t.Lift (F.read o σ hσ) (fun p => amount F.ratio.val (σ p)) :=
  t.read_le hσ ((measurable_amount _).comp hσ) fun _ => le_rfl

theorem Lift.pull_all {S : F.Quantity o P} {m : P → ℕ} {t : Gain F o}
    (h : t.Lift S m) (σ : Q → P) (hσ : Measurable σ) :
    t.Lift (S.pull σ hσ) (fun p => m (σ p)) := h.pull σ hσ fun _ _ => trivial

theorem Lift.right {S : F.Quantity o P} {m : P → ℕ} {t : Gain F o}
    (h : t.Lift S m) (T : F.Quantity o P) :
    t.Lift (S.mul T) m := h.mul (t.scalar_lift T)

theorem grown (w : Fin F.ends.count) (k : Bool) :
    t.Lift (F.grown (r := r) (o := o) w k) (fun p => amount F.ratio.val p.1.1) := by
  cases k with
  | false =>
    rw [Frame.grown]
    exact ((t.read_amount _).right _).scale _ _
  | true =>
    rw [Frame.grown]
    exact (t.read_le _ ((measurable_amount _).comp (measurable_fst.comp measurable_fst))
      (fun p => join_left _ p.1.1 (F.limb w p))).scale _ _

theorem insert (S : F.Quantity o (Fin F.ends.count × Fin r)) (hS : S.weight = Weight.one) :
    t.Lift (F.insert S hS) (fun p => amount F.ratio.val p.1) := by
  unfold Frame.insert
  refine Lift.integral (E := univ) ?_ _ _ _ _ _ _ _ (fun _ _ _ _ => trivial)
  refine Lift.sum _ fun q => ?_
  exact (t.grown q.1 q.2).weigh _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain
end

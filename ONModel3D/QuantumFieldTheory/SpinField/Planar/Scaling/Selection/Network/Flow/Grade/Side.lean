module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Answer

/-! Closing a side and moving its template preserve the grade of that side, including the contacts with all points in the template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open Set
open Motor

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] {F : Frame κ}
    {o : F.Tables} {t : Gain F o} {r : ℕ} {N : Tuning κ} {M : Motor F N r o}

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem shut (t : Gain F o) (k : Bool) (i : Fin F.ends.count) :
    t.Lift (Motor.shut o k i) (fun p => amount F.ratio.val p.1) := by
  unfold Motor.shut
  refine Lift.scale ?_ _ _
  exact t.read_le _ ((measurable_amount _).comp measurable_fst)
    (fun p => by unfold Motor.capped; exact join_left _ _ _)

theorem Lift.side (hd : t.Lift M.density (atPlace F)) (k : Bool) (w : Fin F.ends.count) :
    t.Lift (M.side k w) (fun p => amount F.ratio.val p.1.1) {p | Safe F k w p.1} := by
  have hc : Measurable (fun p : Hulled × Fin r => capped F k w p.1) :=
    (measurable_capped (F := F) k w).comp
    (measurable_fst (α := Hulled) (β := Fin r))
  have he (p : Hulled × Fin r) :
      amount F.ratio.val p.1.1 ≤ amount F.ratio.val (capped F k w p.1) := by
    unfold capped
    exact join_left _ _ _
  unfold Motor.side
  refine Lift.sum _ ?_
  rintro (_ | _ | _ | i)
  · refine Lift.scale ?_ _ _
    exact (hd.denseAt _ _ _ _ _ _ _ _ _ _).lower_under hc
      (measurable_fst.comp measurable_fst) (fun p _ => he p)
  · refine Lift.scale (Lift.weigh ?_ _ _) _ _
    exact ((t.shut k w).pull_all _ _).on (subset_univ _)
  · refine Lift.scale ?_ _ _
    exact (hd.away.pull_all _ _).lower_under hc
      (measurable_fst.comp measurable_fst) (fun p _ => he p)
  refine Lift.scale ?_ _ _
  have hr := measurable_root.comp
    (hc.prodMk ((measurable_tip k w i).comp measurable_fst))
  refine (hd.touch.pull_all _ _).lower_under (measurable_fst.comp hr)
    (measurable_fst.comp measurable_fst) ?_
  exact fun p hp => (hp i).join (large F) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Shell

/-! Lift the response near a point and far outside a diagram. The bordered systems act only on scalar factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open Set
open Motor

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] {F : Frame κ}
    {o : F.Tables} {t : Gain F o} {r : ℕ} {N : Tuning κ} {M : Motor F N r o}

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem husks (t : Gain F o) (G : F.Quantity o ℕ) (hG : G.weight = Weight.one) :
    t.Lift (F.husks N G hG) (fun p => amount F.ratio.val p.1) := by
  unfold Frame.husks
  refine Lift.tally ?_ _ _ _
  exact t.read_le _ ((measurable_amount _).comp (measurable_fst.comp measurable_fst))
    (fun p => by unfold Frame.husk; exact join_left _ _ _)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem stems (t : Gain F o) (i : Fin F.ends.count) (G : F.Quantity o ℕ)
    (hG : G.weight = Weight.one) :
    t.Lift (F.stems N i G hG) (fun p => amount F.ratio.val p.1) := by
  unfold Frame.stems
  refine Lift.tally ?_ _ _ _
  exact t.read_le _ ((measurable_amount _).comp (measurable_fst.comp measurable_fst))
    (fun p => by unfold Frame.stem; exact join_left _ _ _)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem swing (t : Gain F o) (i : Fin F.ends.count) :
    t.Lift (F.swing o i) (fun p => amount F.ratio.val p.1) := by
  unfold Frame.swing
  refine Lift.sum _ fun k => ?_
  cases k with
  | false => exact ((t.read_amount _).weigh _ _).scale _ _
  | true =>
    refine Lift.tally ?_ F.hulled (F.flat o) rfl
    exact t.read_le _ ((measurable_amount _).comp (measurable_fst.comp measurable_fst))
      (fun p => join_left _ p.1.1 (F.crown i p))

theorem Lift.touch (hd : t.Lift M.density (atPlace F)) :
    t.Lift M.touch (fun p => amount F.ratio.val p.1.1) := by
  unfold Motor.touch Frame.contact
  refine Lift.weigh (Lift.sum _ ?_) _ _
  rintro (_ | c | w)
  · exact (hd.halo _ _ _).scale _ _
  · exact (((t.husks _ _).pull_all _ _).weigh _ _).scale _ _
  exact (((t.stems w _ _).pull_all _ _).weigh _ _).scale _ _

omit [Fintype κ] [DiscreteMeasurableSpace κ] in
theorem Lift.away (hd : t.Lift M.density (atPlace F)) :
    t.Lift M.away (fun p => amount F.ratio.val p.1.1) := by
  unfold Motor.away Frame.distant
  refine Lift.sum _ ?_
  rintro (_ | _ | w)
  · exact (hd.exterior _ _ _).scale _ _
  · exact (((t.read_amount _).pull_all _ _).weigh _ _).scale _ _
  exact (((t.swing w).pull_all _ _).weigh _ _).scale _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain
end

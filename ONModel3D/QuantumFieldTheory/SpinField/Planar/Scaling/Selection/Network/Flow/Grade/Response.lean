module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Edges

/-! A single exponential price in the number of consecutive mark intervals lifts the complete magnetic response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open Set
open Motor

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] {F : Frame κ}
    {o : F.Tables} {t : Gain F o} {r : ℕ} {N : Tuning κ} {M : Motor F N r o}

theorem Lift.motor (hd : t.Lift M.density (atPlace F)) (hf : Fit F) :
    t.Lift M.response (fun p => amount F.ratio.val p.1)
      {p | Legal F.protect F.ratio.val p.1.2} := by
  unfold Motor.response
  refine Lift.sum _ fun k => ?_
  cases k with
  | true =>
    refine Lift.scale ?_ _ _
    refine (hd.answer hf).pull (fun p : Family × Fin r => ((p.1,shelter F N p.1),p.2)) _ ?_
    exact fun _ hp => hp
  | false => exact (hd.edges hf).scale _ _

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Nonempty κ] {V : Family → ℝ}

theorem response (t : Gain F o) (s : F.Solvable ι N r o V) (hf : Fit F) :
    t.Lift s.response (fun p => total p.1) {p | Legal F.protect F.ratio.val p.1.2} := by
  have hd : t.Lift s.motor.density (atPlace F) := t.density s
  refine (hd.motor hf).lower ((measurable_amount _).comp measurable_fst)
    (measurable_total.comp measurable_fst) ?_
  exact fun p hp => (amount_eq hf.one (large F) hp).symm.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Seam

/-! Only terms corresponding to actual magnetic roots contribute to the count. Legality of the parent therefore suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open Set
open Motor

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] {F : Frame κ}
    {o : F.Tables} {t : Gain F o} {r : ℕ} {N : Tuning κ} {M : Motor F N r o}

def admissible (F : Frame κ) (p : Hulled × Fin r) := Legal F.protect F.ratio.val p.1.1.2

theorem Lift.touches (hd : t.Lift M.density (atPlace F)) (hf : Fit F) :
    t.Lift M.touches (fun p => amount F.ratio.val p.1.1) {p | admissible F p} := by
  unfold Motor.touches
  refine Lift.average (E := {p | admissible F p.1 ∧ IsPoint p.1.1.1 p.2}) ?_ _ _ _ _ _ _ _ ?_
  · refine Lift.scale ?_ _ _
    refine (hd.touch.pull_all roots measurable_roots).lower_under
      ((measurable_fst.comp measurable_fst).comp measurable_roots)
      (measurable_fst.comp (measurable_fst.comp measurable_fst)) ?_
    exact fun p hp => (root_point hf.one (large F) hp.1 hp.2).root (large F)
  intro p hp m hm
  refine ⟨hp,?_⟩
  by_contra he
  exact hm (ite_eq_right he)

theorem Lift.raw (hd : t.Lift M.density (atPlace F)) (hf : Fit F) :
    t.Lift M.raw (fun p => amount F.ratio.val p.1.1) {p | admissible F p} := by
  unfold Motor.raw
  refine Lift.sum _ fun k => ?_
  fin_cases k
  · exact ((hd.dense _ _ _ _ _ _ _ _ _).on (subset_univ _)).scale _ _
  · exact (hd.touches hf).scale _ _
  exact (hd.away.on (subset_univ _)).scale _ _

theorem Lift.answer (hd : t.Lift M.density (atPlace F)) (hf : Fit F) :
    t.Lift M.answer (fun p => amount F.ratio.val p.1.1) {p | admissible F p} := by
  unfold Motor.answer
  refine Lift.sum _ fun k => ?_
  cases k with
  | true => exact hd.raw hf
  | false =>
    refine Lift.scale (Lift.weigh ?_ _ _) _ _
    exact ((t.read_amount _).pull_all _ _).on (subset_univ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain
end

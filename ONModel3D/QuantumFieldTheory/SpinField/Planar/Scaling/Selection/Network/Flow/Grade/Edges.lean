module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Side

/-! The two lost levels per seam are uniform in its position, the template index, and the number of marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open Set
open Motor

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] {F : Frame κ}
    {o : F.Tables} {t : Gain F o} {r : ℕ} {N : Tuning κ} {M : Motor F N r o}

def active (F : Frame κ) (p : Site' r) : Prop :=
  Legal F.protect F.ratio.val p.1.1.2 ∧ IsMark p.1.1 p.2

def partAmount (F : Frame κ) (k : Bool) (p : Site' r) : ℕ :=
  amount F.ratio.val (half F k p).1

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem measurable_part (F : Frame κ) (k : Bool) : Measurable (partAmount (r := r) F k) :=
  (measurable_amount _).comp (measurable_fst.comp (measurable_half k))

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem shut_half (t : Gain F o) (i : Fin F.ends.count) (k : Bool) :
    t.Lift ((Motor.shut o k i).pull (half (r := r) F k) (measurable_half _))
      (partAmount F k) {p | active F p} :=
  (t.shut k i).pull _ _ fun _ _ => trivial

theorem Lift.side_half (hd : t.Lift M.density (atPlace F)) (hf : Fit F)
    (i : Fin F.ends.count) (k : Bool) :
    t.Lift ((M.side k i).pull (fun p => (half F k p,p.1.2)) (measurable_halfRow _))
      (partAmount F k) {p | active F p} :=
  (hd.side k i).pull _ _ fun _ hp => safe hf (large F) hp.1 hp.2 k i

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem Lift.blend {S T : F.Quantity o (Site' r)} (k : Bool)
    (hS : t.Lift S (partAmount F k) {p | active F p})
    (hT : t.Lift T (partAmount F (!k)) {p | active F p}) :
    t.Lift (S.mul T) (fun p => amount F.ratio.val p.1.1) {p | active F p} := by
  refine (hS.mul hT).change ((measurable_part F k).add (measurable_part F (!k)))
    ((measurable_amount _).comp (measurable_fst.comp measurable_fst)) 2 ?_
  intro p _
  have h := split_le (large F) (seam F p) p.1.1
  cases k with
  | true => exact h
  | false =>
    rw [Nat.add_comm (amount _ _) (amount _ _)] at h
    exact h

theorem Lift.edges (hd : t.Lift M.density (atPlace F)) (hf : Fit F) :
    t.Lift M.edges (fun p => amount F.ratio.val p.1)
      {p | Legal F.protect F.ratio.val p.1.2} := by
  unfold Motor.edges
  refine Lift.average (E := {p | active F p}) (Lift.sum _ ?_) _ _ _ _ _ _ _ ?_
  · rintro ⟨⟨i,j⟩,k⟩
    fin_cases k
    · exact ((Lift.blend true (t.shut_half i true) (hd.side_half hf j false)).weigh _ _).scale _ _
    · exact ((Lift.blend false (t.shut_half j false) (hd.side_half hf i true)).weigh _ _).scale _ _
    exact ((Lift.blend true (t.shut_half i true) (t.shut_half j false)).weigh _ _).scale _ _
  intro p hp m hm
  refine ⟨hp,?_⟩
  by_contra he
  exact hm (ite_eq_right he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain
end

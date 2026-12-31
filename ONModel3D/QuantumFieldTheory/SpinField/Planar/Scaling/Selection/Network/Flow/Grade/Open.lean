module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Open

/-! Every opening, including the product of a closed side and a recursively opened side, costs at most two powers. The number of openings is fixed before varying the input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open Flow.Frame (Place)

variable {κ : Type} {F : Frame κ} {o : F.Tables} {t : Gain F o} {r : ℕ}
    {X Y : F.Quantity o (Place r)}

def atPlace (F : Frame κ) (p : Place r) := amount F.ratio.val p.1

theorem measurable_atPlace (F : Frame κ) : Measurable (atPlace (r := r) F) :=
  (measurable_amount _).comp measurable_fst

theorem closed (i j : Fin F.ends.count) (k : Bool) (p : Place r) :
    atPlace F p ≤ amount F.ratio.val (F.closed i k p) +
      amount F.ratio.val (F.closed j (!k) p) + 2 := by
  have h := split_le (large F) (F.gate p) p.1
  cases k with
  | true => exact h.trans (Nat.add_le_add_right
      (Nat.add_le_add (join_left _ _ _) (join_left _ _ _)) _)
  | false =>
    rw [Nat.add_comm (amount _ _) (amount _ _)] at h
    exact h.trans (Nat.add_le_add_right (Nat.add_le_add (join_left _ _ _) (join_left _ _ _)) _)

theorem Lift.closed (hx : t.Lift X (atPlace F))
    (i j : Fin F.ends.count) (k : Bool) :
    t.Lift ((X.pull (fun p => (F.closed i k p,p.2))
      ((F.measurable_closed i k).prodMk measurable_snd)).mul
        (F.read o (F.closed j (!k)) (F.measurable_closed j (!k)))) (atPlace F) := by
  have h₁ := hx.pull_all (fun p : Place r => (F.closed i k p,p.2))
    ((F.measurable_closed i k).prodMk measurable_snd)
  have h₂ := t.read_amount (F.measurable_closed (r := r) j (!k))
  exact (h₁.mul h₂).change
    (((measurable_amount _).comp (F.measurable_closed i k)).add
      ((measurable_amount _).comp (F.measurable_closed j (!k))))
    (measurable_atPlace F) 2 fun p _ => Gain.closed i j k p

theorem Lift.opened (hx : t.Lift X (atPlace F))
    (K : F.Quantity o (Fin F.ends.count × Fin F.ends.count)) (hK : K.weight = Weight.one)
    (n : ℕ) : t.Lift (F.opened X K hK n) (atPlace F) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Frame.opened]
    refine Lift.sum _ ?_
    rintro (_ | _ | ⟨q,k⟩)
    · rw [Frame.openTerm]
      exact hx.scale _ _
    · rw [Frame.openTerm]
      have h := (ih.pull_all F.dropped F.measurable_dropped).change
        ((measurable_atPlace F).comp F.measurable_dropped) (measurable_atPlace F)
        2 (fun p _ => drop_le (large F) (F.gate p) p.1)
      exact h.scale _ _
    rw [Frame.openTerm]
    exact ((ih.closed _ _ k).weigh _ _).scale _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain
end

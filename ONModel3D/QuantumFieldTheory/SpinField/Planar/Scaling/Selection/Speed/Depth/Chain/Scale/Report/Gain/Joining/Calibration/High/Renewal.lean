module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Splice

/-! Finite forward renewal on graph representatives. A causal response
through a given horizon suffices to identify the output at that horizon. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Network.Flow.Slot Finset

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : ℕ → E →L[ℝ] E) (F : V →L[ℝ] E) (D : V →L[ℝ] V) (r : E →L[ℝ] V)

def renewal : ℕ → E →L[ℝ] E
  | 0 => 1
  | n+1 => A n + ∑ j ∈ range n, (A j).comp (F.comp (D.comp (r.comp (renewal (n-j)))))
termination_by n => n
decreasing_by omega

variable {A} {T : Line E →L[ℝ] Line E} (ht : Causal T A)
    (x : E) (w : Line V) (hw : ∀ m ≤ (0:ℤ), w m = 0)

def whole (T : Line E →L[ℝ] Line E) (F : V →L[ℝ] E) (x : E) (w : Line V) :=
  (1 + T) (Line.atom x) + T (Line.move 0 F w)

include ht hw

theorem whole_zero : whole T F x w 0 = x := by
  have hz (m : ℤ) (hm : m < 0) : Line.move 0 F w m = 0 := by
    rw [Line.move_apply,sub_zero,hw _ hm.le,map_zero]
  change Line.atom x 0 + T (Line.atom x) 0 + T (Line.move 0 F w) 0 = _
  rw [ht.before _ le_rfl,ht.finite _ hz,history_nonpos _ _ le_rfl,Line.atom_apply,
    ite_eq_left rfl,add_zero,add_zero]

theorem whole_succ (n : ℕ) :
    whole T F x w (n+1 : ℕ) = A n x + ∑ j ∈ range n, A j (F (w (n-j : ℕ))) := by
  have hz (m : ℤ) (hm : m < 0) : Line.move 0 F w m = 0 := by
    rw [Line.move_apply,sub_zero,hw _ hm.le,map_zero]
  let k : ℤ := ↑(n+1 : ℕ)
  change Line.atom x k + T (Line.atom x) k + T (Line.move 0 F w) k = _
  unfold k
  rw [Line.atom_apply,ite_eq_right (by omega),zero_add,ht.finite _ hz,history,
    Int.toNat_natCast,sum_range_succ,Nat.cast_succ,ht.single,sub_self,Line.move_apply,
    sub_zero,hw _ le_rfl,map_zero,map_zero,add_zero]
  refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
  rw [mem_range] at hj
  rw [Line.move_apply,sub_zero,show (n:ℤ)+1-((j:ℤ)+1) = ↑(n-j : ℕ) by omega]
  rfl

theorem renewal_eq (n : ℕ)
    (he : ∀ j : ℕ, 0 < j → j ≤ n → w j = D (r (whole T F x w j))) :
    renewal A F D r n x = whole T F x w n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [renewal,Nat.cast_zero,whole_zero F ht x w hw]
      rfl
    | succ n =>
      rw [renewal,_root_.add_apply,_root_.sum_apply,whole_succ F ht x w hw]
      refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
      rw [mem_range] at hj
      simp only [ContinuousLinearMap.comp_apply]
      rw [ih (n-j) (by omega) (fun k hk hk' => he k hk (by omega)),he _ (by omega) (by omega)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end

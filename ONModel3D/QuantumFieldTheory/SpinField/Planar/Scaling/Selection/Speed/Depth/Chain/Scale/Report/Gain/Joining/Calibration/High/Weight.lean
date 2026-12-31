module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Denominator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Inverse

/-! Changing the mark price multiplies each reading by a power of a.
A positive ladder of length n+1 has n marks, so its compensation takes
one further factor. The pairing at zero remains unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Network Network.Flow Network.Flow.Slot

def weight (a : ℝ) (V : Family → ℝ) (w : Family) := a^count w.2 * V w

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {a : ℝ} {o : F.Tables} {η : Wide} {V : Family → ℝ} {N : Tuning κ}

def adjust (a : ℝ) : ListTable κ →L[ℝ] ListTable κ :=
  pullback id measurable_id (fun p => if p.1 = 0 then 1 else a) .of_discrete
    (le_max_of_le_left zero_le_one : 0 ≤ max 1 |a|) (fun _ => by
      split
      · rw [abs_one]
        exact le_max_left _ _
      exact le_max_right _ _)

def table (a : ℝ) (o : F.Tables) (η : Wide) (x : Table.Map F.Tone) :=
  adjust a (ladders o η x)

theorem table_analytic (a : ℝ) (o : F.Tables) (η : Wide) :
    AnalyticAt ℝ (table a o η) (F.slice o η.width) :=
  ((adjust a).analyticAt _).comp (ladders_analytic o η)

variable (hv : Steady F.cost F.period_pos o (weight a V)) (hp : F.Paid N F.bound)

include hv hp

theorem table_entry (η : Wide) (n : ℕ) (i j : κ) :
    entry i j (atLevel n (table a o η (F.slice o η.width))) =
      a^n * (F.ladders o).form V (n,i,j) := by
  rw [atLevel_entry,table,adjust,pullback_apply,id_eq,ladders,F.put_slice,
    Symbol.sampled_base _ rfl hv,Symbol.bounded_form _ rfl hv,Frame.ladders_form hp,Frame.ladders_form hp]
  have he (q : Fin F.ends.count × Fin F.ends.count) :
      count (F.bridge q.1 q.2 n).2 = n-1 := by
    cases n with
    | zero =>
      rw [Frame.bridge_zero,count_join,Frame.topWord,Frame.lowWord,Pattern.count_at,
        Pattern.count_at]
    | succ n => exact F.count_bridge _ _ n
  simp only [weight,he]
  rw [← mul_assoc,← mul_assoc,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  cases n with
  | zero => simp
  | succ n =>
    simp only [ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,
      pow_succ]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end

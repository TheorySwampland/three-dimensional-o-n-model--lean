module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Formula

/-! Split a ladder before summing its endpoint words. Each retained coefficient still carries the full length compensation and is paid for separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock

open Filter Finset Network
open scoped Topology

namespace Schedule

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} (T : Schedule F) (o : F.Tables) (u : Flow.Wide)

abbrev Index (T : Schedule F) := Fin (T.cap+1)
abbrev Input (T : Schedule F) := T.Index → Table.Map F.Tone

def piece (d : T.Index) : F.Quantity o (ℕ × (κ × κ)) :=
  Flow.Symbol.sum (fun q : Pair F =>
    F.scale (F.read o (fun p : ℕ × (κ × κ) => F.bridge q.1 q.2 p.1) .of_discrete)
      Flow.Weight.one
      (fun p => if T.tick q p.1 = d then
        F.rung p.1 * (F.ends.left p.2.1 q.1 * F.ends.right p.2.2 q.2) else 0) .of_discrete)
    Flow.Weight.one fun _ => rfl

theorem piece_value (hp : F.Paid N F.bound) (d : T.Index) (Y : Flow.Family → ℝ)
    (n : ℕ) (i j : κ) :
    (T.piece o d).form Y (n,i,j) =
    ∑ q : Pair F, if T.tick q n = d then
      F.rung n * ((F.ends.left i q.1 * F.ends.right j q.2) * Y (F.bridge q.1 q.2 n)) else 0 := by
  unfold piece Flow.Symbol.sum
  dsimp only
  refine sum_congr rfl fun q _ => ?_
  erw [Flow.Frame.scale_read]
  · split <;> simp only [mul_assoc,zero_mul]
  · split
    · exact hp.bridge q.1 q.2 i j n
    · rw [abs_zero,zero_mul]
      exact F.bound_nonneg

def chart (X : T.Input) : Table.Map (ℕ × (κ × κ)) :=
  ∑ d, (T.piece o d).sampled u (F.put o u.width (X d))

def base : T.Input := fun _ => F.slice o u.width

theorem analytic : AnalyticAt ℝ (T.chart o u) (T.base o u) := by
  apply Finset.analyticAt_fun_sum
  intro d _
  have h := ((T.piece o d).analytic_sampled u).comp_of_eq
    (Flow.Slot.put_analytic o u _) (F.put_slice o u.width)
  exact h.comp_of_eq (f := fun X : T.Input => X d)
    ((ContinuousLinearMap.proj d : T.Input →L[ℝ] Table.Map F.Tone).analyticAt (T.base o u)) rfl

theorem formula (hp : F.Paid N F.bound) :
    ∀ᶠ X in 𝓝 (T.base o u), ∀ n i j, T.chart o u X (n,i,j) =
      F.rung n * ∑ q : Pair F, (F.ends.left i q.1 * F.ends.right j q.2) *
        Flow.value F.cost F.period_pos (F.put o u.width (X (T.tick q n))) u.width
          (F.bridge q.1 q.2 n) := by
  have h (d : T.Index) :
      Tendsto (fun X : T.Input => X d) (𝓝 (T.base o u)) (𝓝 (F.slice o u.width)) :=
    (continuous_apply d).tendsto _
  filter_upwards [eventually_all.mpr fun d => (h d).eventually
    (Lag.sampled_value (T.piece o d) rfl u)] with X hx n i j
  change Table.eval (n,i,j) (T.chart o u X) = _
  rw [chart,map_sum,mul_sum]
  simp only [Table.eval_apply,hx,T.piece_value o hp]
  rw [sum_comm]
  exact sum_congr rfl fun q _ => by simp

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Tally.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Tail

/-! Evaluate the finite endpoint sums on the measured table before comparing the halo and exterior terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Tally

open Network Network.Flow MeasureTheory
open Network.Flow.Frame (unit)
open scoped Classical
variable {κ : Type} {F : Frame κ} {T : Tuning κ} {W : Flow.Family → ℝ}
    {o : F.Tables} {P : Type} [MeasurableSpace P]
    {i j : Fin F.ends.count} {c b : Fin 2}

open Joint.Density (unitExterior staged funded Priced)
variable {d : ℕ} (E : F.Quantity o (Frame.Place d)) (hE : E.weight = F.placed d)

set_option maxHeartbeats 800000 in
theorem tail_form (ha : Room.Ample F T F.bound) (b : Fin F.ends.count) (j : Fin d) :
    (F.tail T E hE).form W (b,j) = (unitExterior E hE T b).form W (unit,j) := by
  unfold Frame.tail Symbol.sum
  dsimp only
  refine (Finset.sum_congr rfl (g := fun k => (if b = k then (1:ℝ) else 0) *
    (unitExterior E hE T k).form W (unit,j)) (fun k _ => ?_)).trans (by simp)
  have h : Weight.Pays Weight.one Weight.one
      (fun q : Fin F.ends.count × Fin d => if q.1 = k then 1 else 0) F.bound (b,j) := by
    apply Room.same_weight
    split_ifs
    · exact abs_one.trans_le ha.bounds.one
    exact abs_zero.trans_le F.bound_nonneg
  exact congrArg (· * (unitExterior E hE T k).form W (unit,j)) (Weight.trim_eq h)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

theorem source_form (G : F.Quantity o ℕ) (hG : G.weight = Weight.one)
    (hq : F.Paid T F.bound) (a : κ) (c : Fin 2) (j : Fin d) :
    (F.source T E hE G hG).form W (a,c,j) =
      ∑ k, F.ends.left a k * (F.halo T E hE G hG).form W (F.sample T k c,j) := by
  unfold Frame.source Frame.probe Symbol.sum
  dsimp only
  refine Finset.sum_congr rfl fun k _ => ?_
  exact congrArg (· * (F.halo T E hE G hG).form W (F.sample T k c,j))
    (Weight.trim_one F.ratio.property F.cost_pos
      (σ := fun q : κ × (Fin 2 × Fin d) => Frame.rooted (F.sample T k q.2.1))
      .of_discrete (u := fun q : κ × (Fin 2 × Fin d) => F.ends.left q.1 k)
      (K := F.bound) (p := (a,c,j)) (hq.probe k a c))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Tally
end

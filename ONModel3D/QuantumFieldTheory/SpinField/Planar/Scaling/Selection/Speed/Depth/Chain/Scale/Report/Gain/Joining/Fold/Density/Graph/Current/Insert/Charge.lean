module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Column

/-! An insertion remains in the original template colors until the final comparison. Only the last contraction uses the solution of the marginal period equation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert

open Filter Finset Network
open Network.Flow (Frame Wide Tuning Hulled)
open Network.Flow.Joint.Change (solution)
open Network.Flow.Joint.Density (solution_rates unknown_form)
open scoped Classical Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5100

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {F : Frame κ}
    {o : F.Tables} {N : Tuning κ} {r : ℕ} {V : Flow.Family → ℝ}
    (s : F.Solvable ι N r o V) {α u : Wide} {τ : ℝ}

def column (i : ι) : F.Quantity o (κ × Fin 1) :=
  F.act s.twin rfl (F.fixedTable o (fun p : κ × Fin 1 => s.spread (p.1,i))) rfl

def charge (i : ι) : F.Quantity o (Fin F.ends.count × Fin 1) :=
  F.charge (column s i) rfl

theorem charge_form (W : Flow.Family → ℝ) (i : ι) (b : Fin F.ends.count) :
    (charge s i).form W (b,0) =
      ∑ a, (∑ c, s.twin.form W (a,c) * s.spread (c,i)) * F.ends.right a b := rfl

theorem solution_widen (h : α.val ≤ u.val) :
    ∀ᶠ z in 𝓝 (F.slice o α.width), solution s u (F.widen α.val u.val z) = solution s α z := by
  have ht : Tendsto (F.widen α.val u.val) (𝓝 (F.slice o α.width)) (𝓝 (F.slice o u.width)) :=
    (F.slice_widen s.steady α u h) ▸ (F.widen α.val u.val).continuous.tendsto _
  filter_upwards [s.rates_widen α u h,ht.eventually (solution_rates s u),solution_rates s α]
    with z hz hu hα
  rw [Function.comp_apply,hz] at hu
  rw [solution,solution,← hu,← hα,Function.comp_apply]

theorem charge_solution (h : α.val ≤ u.val) :
    ∀ᶠ z in 𝓝 (F.slice o α.width), ∀ (b : Fin F.ends.count) (k : Fin r),
      let W := Flow.value F.cost F.period_pos (F.put o α.width z) α.width
      ∑ i, (charge s i).form W (b,0) * Flow.entry i k (solution s u (F.widen α.val u.val z)) =
        (F.charge s.column rfl).form W (b,k) := by
  filter_upwards [solution_widen s h,unknown_form s α] with z hz hu b k
  intro W
  rw [hz]
  change (∑ i, (charge s i).form W (b,0) * Flow.entry i k ((s.equationAt α).solution z).2.1) =
    ∑ a, (∑ c, s.twin.form W (a,c) * ∑ i, s.spread (c,i) *
      s.unknown.form W (.inl (i,k))) * F.ends.right a b
  simp only [charge_form,Finset.sum_mul,Finset.mul_sum,show ∀ i, s.unknown.form W (.inl (i,k)) =
    Flow.entry i k ((s.equationAt α).solution z).2.1 from fun i => hu i k]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [mul_right_comm]
    simp only [mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert
end

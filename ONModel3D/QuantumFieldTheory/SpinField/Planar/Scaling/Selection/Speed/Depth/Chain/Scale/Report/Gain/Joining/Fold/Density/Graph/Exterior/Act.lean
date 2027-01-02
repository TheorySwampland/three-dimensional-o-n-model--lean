module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Place

/-! Every time slot in a finite left action is multiplied by the same actual matrix at that width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Filter Network
open Network.Flow (Frame Wide Weight Symbol)
open Fold.Time
open scoped Classical Topology

variable {κ ι σ : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype σ] [MeasurableSpace σ] [DiscreteMeasurableSpace σ]
    {F : Frame κ} {o : F.Tables} {r : ℕ} {τ : ℝ}
    {X : F.Quantity o (ι × Fin r)}

def sampled (A : F.Quantity o (σ × ι)) (u : Wide) (T : F.Tables) :
    (ι → ℝ) →L[ℝ] σ → ℝ :=
  Flow.matrix (A.sampled u T)

theorem sampled_entry (A : F.Quantity o (σ × ι)) (u : Wide) (T : F.Tables) (i : σ) (j : ι) :
    Flow.entry i j (sampled A u T) = A.map T (u,i,j) := by
  rw [sampled,Flow.entry_matrix]
  rfl

theorem sampled_analytic (A : F.Quantity o (σ × ι)) (u : Wide) :
    AnalyticAt ℝ (sampled A u) o :=
  ((Flow.matrix (κ := σ) (ι := ι)).analyticAt _).comp (A.analytic_sampled u)

theorem sampled_fixed (F : Frame κ) (o T : F.Tables) (u : Wide) (f : σ × ι → ℝ) :
    sampled (F.fixedTable o f) u T = Flow.matrix (Flow.bounded f) := by
  refine Flow.matrix_ext fun i j => ?_
  rw [sampled_entry,Flow.entry_matrix,Flow.bounded_finite]
  rfl

theorem sampled_swap (A : F.Quantity o (σ × ι)) (u : Wide) (T : F.Tables) :
    sampled (A.pull Prod.swap .of_discrete) u T = transpose (sampled A u T) := by
  refine Flow.matrix_ext fun i j => ?_
  rw [sampled_entry,transpose_entry,sampled_entry]
  exact one_mul _

set_option maxHeartbeats 1200000 in
theorem act_slot (h : Flat τ X) (A : F.Quantity o (σ × ι)) (hA : A.weight = Weight.one)
    (hx : X.weight = Weight.one) (u : Wide) (T : F.Tables) (n : ℤ) (i : σ) (j : Fin r) :
    (h.act A hA hx).map T (u,n,i,j) =
      ∑ b, Flow.entry i b (sampled A u T) * h.map T (u,n,b,j) := by
  rw [← Table.eval_apply]
  dsimp only [Flat.act,Timed.added]
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sampled_entry]
  change Time.repeatAt _ ((A.pull (fun q : σ × Fin r => (q.1,b)) .of_discrete).map T)
    (u,n,i,j) * (1 * h.map T (u,n,b,j)) = _
  rw [Time.repeat_apply,one_mul]
  exact congrArg (· * h.map T (u,n,b,j)) (one_mul _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end

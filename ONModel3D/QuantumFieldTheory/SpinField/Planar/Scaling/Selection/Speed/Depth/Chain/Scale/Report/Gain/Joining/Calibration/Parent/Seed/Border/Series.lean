module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border.Convergence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Chart

/-! On one neighborhood all released propagator coefficients are absolutely summable at the true reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border

open Filter Finset Network Network.Flow
open Slot (Block atLevel ladders)
open MeasureTheory
open scoped Classical Topology Ring

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {o : F.Tables} {N : Tuning κ} {V : Flow.Family → ℝ}
    {r : ℕ} (s : F.Solvable ι N r o V)
    (G : F.Quantity o ℕ) (hG : G.weight = Weight.one)
    {μ : Wide}

def Converges (W : Flow.Family → ℝ) : Prop :=
  ∀ i j, HasSum (fun n => F.release n * (s.ladder.form W (n,i,j) * G.form W n))
    ((F.propagator s.ladder rfl G hG).form W (i,j))

theorem converges (μ : Wide) :
    ∀ᶠ y in 𝓝 (F.slice o μ.width),
      Converges s G hG (Flow.value F.cost F.period_pos (F.put o μ.width y) μ.width) := by
  filter_upwards [Slot.sampled_entry μ s.ladder rfl,Slot.sampled_entry μ G hG] with y ha hb i j
  let W := Flow.value F.cost F.period_pos (F.put o μ.width y) μ.width
  let A := s.ladder.sampled μ (F.put o μ.width y)
  let B := G.sampled μ (F.put o μ.width y)
  let f := fun n => F.release n * (s.ladder.form W (n,i,j) * G.form W n)
  have hs : Summable f := by
    refine .of_norm_bounded (F.release_summable.mul_right (‖A‖*‖B‖)) fun n => ?_
    unfold f W
    rw [← ha,← hb,norm_mul,norm_mul,Real.norm_eq_abs (F.release n)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (Table.norm_eval_le A (n,i,j))
      (Table.norm_eval_le B n) (norm_nonneg _) (norm_nonneg _)) (abs_nonneg _)
  change HasSum f (∫ n, f n ∂Measure.count)
  rw [count_series hs.hasSum]
  exact hs.hasSum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border
end

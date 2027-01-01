module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Union

/-! Exchange total-degree sums with component sums, retaining the order inside each pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle

open Finset
open Acceleration.Start (Operation)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {H L : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {D : Operation G} {E : Operation H} {R : Operation L}
    {A : ℕ → ℕ → G →ₗ[ℝ] H →ₗ[ℝ] L} {p q n k : ℕ}

omit [NormedSpace ℝ G] in
theorem grid (n : ℕ) (F : ℕ → ℕ → ℕ → ℕ → G) :
    splitAt n (fun a b => splitAt a (fun i j => splitAt b (F i j))) =
      splitAt n (fun a b => splitAt a (fun i k =>
        splitAt b (fun j l => F i j k l))) := by
  rw [group n (fun i j b => splitAt b (F i j)),
    group n (fun i k b => splitAt b (fun j l => F i j k l))]
  exact Shuffle.congr fun i q _ => cross q (F i)

theorem project (n : ℕ) (A : G →ₗ[ℝ] H →ₗ[ℝ] L)
    (P : ℕ → ℕ → G) (Q : ℕ → ℕ → H) :
    splitAt n (fun a b => A (splitAt a P) (splitAt b Q)) =
    splitAt n (fun a b => splitAt a (fun i k => splitAt b (fun j l => A (P i j) (Q k l)))) := by
  rw [grid n (fun i k j l => A (P i j) (Q k l))]
  exact Shuffle.congr fun a b _ => by
    simp only [splitAt,map_sum,LinearMap.sum_apply]
    exact sum_comm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle
end

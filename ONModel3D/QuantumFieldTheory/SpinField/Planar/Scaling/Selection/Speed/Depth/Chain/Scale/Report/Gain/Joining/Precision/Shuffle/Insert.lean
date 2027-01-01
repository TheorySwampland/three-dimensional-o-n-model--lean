module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Compatible

/-! The inserted coefficient has the same total degree regardless of which component receives it. -/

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
variable (h : Compatible n D E R A) (hk : p+q < n) (X : ℕ → G) (Y : ℕ → H)
include h hk

theorem Compatible.sources (m : ℕ) :
    splitAt m (fun a b => splitAt a (fun i j => A (p+1) q (D.insert p i (X j)) (Y b))) +
    splitAt m (fun a b => splitAt b (fun i j => A p (q+1) (X a) (E.insert q i (Y j)))) =
    splitAt m (fun i j => R.insert (p+q) i (series (A p q) X Y j)) := by
  rw [group m (fun i j b => A (p+1) q (D.insert p i (X j)) (Y b)),
    cross m (fun a i j => A p (q+1) (X a) (E.insert q i (Y j))),together]
  refine Shuffle.congr fun i j _ => ?_
  rw [series,together]
  unfold splitAt
  rw [map_sum]
  exact sum_congr rfl fun a _ => h.insert p q hk i (X a) (Y (j-a))

theorem Compatible.explicit (m : ℕ) :
    splitAt m (fun a b => ((a+1:ℕ):ℝ) • A (p+1) q (D.relax p (X (a+1))) (Y b)) +
    splitAt m (fun a b => ((b+1:ℕ):ℝ) • A p (q+1) (X a) (E.relax q (Y (b+1)))) =
    ((m+1:ℕ):ℝ) • R.relax (p+q) (series (A p q) X Y (m+1)) := by
  have he := derivative m (fun a b => R.relax (p+q) (A p q (X a) (Y b)))
  rw [together,series]
  refine Eq.trans ?_ (he.symm.trans ?_)
  · exact Shuffle.congr fun a b _ => by rw [h.left p q hk,h.right p q hk]
  unfold splitAt
  rw [map_sum]
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle
end

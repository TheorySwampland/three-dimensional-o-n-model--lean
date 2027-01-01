module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Union.Law

/-! The two insertion terms and the two explicit derivatives combine after applying a symmetric test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle

open Finset
open Acceleration.Start (Operation)
variable {G H L : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {D : Operation G} {E : Operation H} {R : Operation L}
    {A : ℕ → ℕ → G →ₗ[ℝ] H →ₗ[ℝ] L} {p q n k : ℕ}
    {ok : ℕ → (L →ₗ[ℝ] ℝ) → Prop} {f : L →ₗ[ℝ] ℝ}
variable (h : Tested n D E R A ok) (hk : p+q < n) (hf : ok (p+q+1) f)
    (X : ℕ → G) (Y : ℕ → H)
include h hk hf

theorem Tested.sources (m : ℕ) :
    f (splitAt m (fun a b => splitAt a (fun i j => A (p+1) q (D.insert p i (X j)) (Y b))) +
      splitAt m (fun a b => splitAt b (fun i j => A p (q+1) (X a) (E.insert q i (Y j))))) =
    f (splitAt m (fun i j => R.insert (p+q) i (series (A p q) X Y j))) := by
  rw [group m (fun i j b => A (p+1) q (D.insert p i (X j)) (Y b)),
    cross m (fun a i j => A p (q+1) (X a) (E.insert q i (Y j))),together,through,through]
  refine Shuffle.congr fun i j _ => ?_
  rw [series,together]
  unfold splitAt
  rw [map_sum,map_sum,map_sum]
  exact sum_congr rfl fun a _ => (map_add f _ _).trans (h.insert p q hk i f hf (X a) (Y (j-a)))

theorem Tested.explicit (m : ℕ) :
    f (splitAt m (fun a b => ((a+1:ℕ):ℝ) • A (p+1) q (D.relax p (X (a+1))) (Y b)) +
      splitAt m (fun a b => ((b+1:ℕ):ℝ) • A p (q+1) (X a) (E.relax q (Y (b+1))))) =
    f (((m+1:ℕ):ℝ) • R.relax (p+q) (series (A p q) X Y (m+1))) := by
  have he := derivative m (fun a b => R.relax (p+q) (A p q (X a) (Y b)))
  rw [together,series]
  refine Eq.trans ?_ (congrArg f (he.symm.trans ?_))
  · rw [through,through]
    exact Shuffle.congr fun a b _ => by
      rw [map_add,map_add,map_smul,map_smul,map_smul,map_smul,
        h.left p q hk f hf,h.right p q hk f hf]
  unfold splitAt
  rw [map_sum]

theorem Tested.rule (m : ℕ) :
    f (series (A (p+1) q) (Shuffle.advance D p X) Y m +
      series (A p (q+1)) X (Shuffle.advance E q Y) m) =
    f (Shuffle.advance R (p+q) (series (A p q) X Y) m) := by
  rw [show Shuffle.advance R (p+q) (series (A p q) X Y) m =
    ((m+1:ℕ):ℝ) • R.relax (p+q) (series (A p q) X Y (m+1)) +
    splitAt m (fun i j => R.insert (p+q) i (series (A p q) X Y j)) from rfl,
    map_add f (((m+1:ℕ):ℝ) • _),← h.explicit hk hf X Y,← h.sources hk hf X Y,← map_add]
  refine congrArg f ?_
  simp only [series,Shuffle.advance,splitAt,map_add,map_smul,map_sum,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.sum_apply,sum_add_distrib]
  exact add_add_add_comm _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle
end

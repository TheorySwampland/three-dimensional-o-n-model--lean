module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Insert

/-! The ordinary series product intertwines a single graph derivative on independent components. -/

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

theorem Compatible.rule (m : ℕ) :
    series (A (p+1) q) (advance D p X) Y m +
    series (A p (q+1)) X (advance E q Y) m =
    advance R (p+q) (series (A p q) X Y) m := by
  refine Eq.trans ?_ (congrArg₂ (· + ·) (h.explicit hk X Y m) (h.sources hk X Y m))
  simp only [series,advance,splitAt,map_add,map_smul,map_sum,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.sum_apply,sum_add_distrib]
  exact add_add_add_comm _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle
end

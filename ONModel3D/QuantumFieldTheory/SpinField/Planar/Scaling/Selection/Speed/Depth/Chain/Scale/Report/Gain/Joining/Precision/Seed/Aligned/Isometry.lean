module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Return

/-! The support shift is an isometric equivalence. In particular it preserves
the totalized sum of a series without a separate summability assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow Acceleration
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space slide displace measurable_slide)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y : Finset Site} {z : Site}
    {η θ : Wide} {n k l m : ℕ}

namespace Bare

theorem displace_back (e : Register.shift z X = Y) (μ : Space F u r X) :
    displace (back e) (displace e μ) = μ := by
  apply N.ext
  intro f
  simp only [displace,N.eval_reindex]
  exact congrArg (N.eval _ μ) (Table.ext fun w => by simp only [N.pre_apply,slide_back])

theorem back_displace (e : Register.shift z X = Y) (μ : Space F u r Y) :
    displace e (displace (back e) μ) = μ := by
  apply N.ext
  intro f
  simp only [displace,N.eval_reindex]
  exact congrArg (N.eval _ μ) (Table.ext fun w => by simp only [N.pre_apply,back_slide])

def moveEquiv (e : Register.shift z X = Y) : Space F u r X ≃ₗᵢ[ℝ] Space F u r Y where
  toFun := displace e
  invFun := displace (back e)
  left_inv := displace_back e
  right_inv := back_displace e
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' μ := by
    change ‖displace e μ‖ = _
    refine le_antisymm (N.reindex_bound _ _ _) ?_
    conv_lhs => rw [← displace_back e μ]
    exact N.reindex_bound _ _ _

theorem displace_tsum (e : Register.shift z X = Y) (f : ℕ → Space F u r X) :
    displace e (∑' n, f n) = ∑' n, displace e (f n) :=
  (moveEquiv e).toContinuousLinearEquiv.map_tsum

end Bare

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Embed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Result

/-! The marked recipe uses a wider graph space and agrees on the
entire unmarked sector, including its constant component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (tag chart Token measurable_tag measurable_chart)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y : Finset Site}
    {η θ : Wide} {l k m n : ℕ}

open Acceleration.Start (Insertion Source Recipe drop drop_bound width_lower factor_one)

namespace Bare

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : Bare F u r X η θ B) (S : Source F u r θ V)
    {T : Insertion F u r X η θ B}

def recipe : Recipe V (N (Mark F u r X)) (Space F u r X) where
  seed l := (embed F u r X).compContinuousMultilinearMap (S.seed X l)
  run := D.operation
  read n k := (drop F u r X (width_lower D.room (max n X.card) k)).comp (project F u r X)

theorem embeds (h : D.Agrees T) : Embeds (T.recipe S) (D.recipe S) (embed F u r X) where
  seed := fun _ _ => rfl
  relax := fun _ _ _ _ => D.pass_embed T _ _
  insert := fun _ _ hk => h.insert_embed hk
  read := by
    intro n k _ μ
    simp only [recipe,Insertion.recipe,ContinuousLinearMap.comp_apply,project_embed]

theorem registered {P : Inputs V (N (Mark F u r X))}
    (hp : ∀ l m v, P l m v ∈ flag F u r X (l+m)) :
    Registered (D.recipe S) P X.card (flag F u r X) where
  seed := hp
  operation := D.support
  read := by
    intro n k j hj x hx
    simp only [recipe,ContinuousLinearMap.comp_apply,project_zero hx hj,map_zero]

theorem cost_recipe (hx : X.Nonempty) (hc : ∀ x, ‖S.column x‖ ≤ B)
    (hb : 2*Real.exp θ.val ≤ B) :
    (D.recipe S).Cost X.card (Acceleration.Start.factor B (θ.val-η.val)) where
  one := factor_one D.one (sub_pos.mpr D.room)
  seed := by
    intro l
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    refine ((mul_le_of_le_one_left (norm_nonneg _) embed_bound).trans
      (S.seed_bound hx hc hb l)).trans ?_
    have := sub_pos.mpr D.room
    exact pow_le_pow_left₀ (zero_le_one.trans D.one)
      (le_mul_of_one_le_left (zero_le_one.trans D.one)
        (le_add_of_nonneg_right (by positivity))) _
  run := fun _ hn => D.expense hn
  read := by
    intro n _ k _
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (drop_bound _)).trans project_bound)

end Bare

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end

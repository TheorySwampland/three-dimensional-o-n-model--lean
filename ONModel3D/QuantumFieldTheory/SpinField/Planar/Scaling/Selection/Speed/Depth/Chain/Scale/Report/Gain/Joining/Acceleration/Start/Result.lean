module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Single

/-! A translated column and one kernel per Taylor coefficient determine all joint orders of each finite support. We only read a graph when all the requested sites have been registered. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

open MeasureTheory
open Support (Carrier Fiber Space point)
open Letter.Period.Magnetic (N)
open Network.Flow.Slot (price price_pos)

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X Y : Finset Site}
    {η θ : Wide}


namespace Insertion

variable {B : ℝ} (D : Insertion F u r X η θ B) (S : Source F u r θ V)

def recipe : Recipe V (N (Token F u r X)) (Space F u r X) where
  seed := S.seed X
  run := D.operation
  read n k := (drop F u r X (width_lower D.room (max n X.card) k)).comp (select F u r X)

theorem register : (D.recipe S).Register X.card (grade F u r X) where
  seed := S.seed_mem X
  step := D.operation_local
  read := by
    intro n k j hj x hx
    simp only [recipe,ContinuousLinearMap.comp_apply,select_zero hx hj,map_zero]

theorem cost_recipe (hx : X.Nonempty) (hc : ∀ x, ‖S.column x‖ ≤ B)
    (hb : 2*Real.exp θ.val ≤ B) :
    (D.recipe S).Cost X.card (factor B (θ.val-η.val)) where
  one := factor_one D.one (sub_pos.mpr D.room)
  seed := by
    intro l
    refine (S.seed_bound hx hc hb l).trans ?_
    have := sub_pos.mpr D.room
    exact pow_le_pow_left₀ (zero_le_one.trans D.one)
      (le_mul_of_one_le_left (zero_le_one.trans D.one)
        (le_add_of_nonneg_right (by positivity))) _
  run := fun _ hn => D.operation_expense hn
  read := by
    intro n _ k _
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (drop_bound _)).trans select_bound)

def column : V →L[ℝ] Space F u r X :=
  ((drop F u r X D.room.le).comp (select F u r X)).comp
    (continuousMultilinearCurryFin1 ℝ V _ (S.seed X 1))

theorem column_apply (v : V) :
    D.column S v = drop F u r X D.room.le (select F u r X (S.seed X 1 (fun _ => v))) := by
  rw [column,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    continuousMultilinearCurryFin1_apply]
  exact congrArg (fun f => drop F u r X D.room.le (select F u r X (S.seed X 1 f)))
    (funext fun i => by fin_cases i; rfl)

theorem first (v : V) :
    (D.recipe S).read 1 0 ((D.recipe S).seed 1 (fun _ => v)) = D.column S v := by
  simp only [column_apply,recipe,ContinuousLinearMap.comp_apply]
  have aux (a : Wide) (ha : a = θ) (h : η.val ≤ a.val) :
      drop F u r X h = drop F u r X D.room.le := by subst a; rfl
  rw [aux _ (width_zero ..)]

theorem column_zero (h : 1 < X.card) : D.column S = 0 := by
  ext1 v
  rw [column_apply,select_zero (S.seed_mem X 1 _) h,map_zero]
  rfl

theorem column_origin (D : Insertion F u r {0} η θ B) (v : V) :
    D.column S v = includeCell F r S.lower (Finset.Subset.refl {0})
      (drop F (r/2) r {0} D.room.le (S.column 0 v)) := by
  rw [column_apply,S.seed_origin]

def shell (hx : X.Nonempty) (hc : ∀ x, ‖S.column x‖ ≤ B)
    (hb : 2*Real.exp θ.val ≤ B) :
    Shell F u r X V (D.column S) (2*(2*Recipe.rate (factor B (θ.val-η.val)))) :=
  Recipe.input (D.register S) (D.cost_recipe S hx hc hb) hx _ (D.first S)

end Insertion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end

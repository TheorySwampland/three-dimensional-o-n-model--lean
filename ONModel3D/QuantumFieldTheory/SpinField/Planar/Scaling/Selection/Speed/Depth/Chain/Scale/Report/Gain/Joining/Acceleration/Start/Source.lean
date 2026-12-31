module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Sorted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Spacing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Joint

/-! Form the multilinear source graph for precisely one subset of microscopic sites. Keep the singleton column in its original coordinates. -/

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


structure Source (F : Frame κ) (u r : ℝ) (θ : Wide)
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  pos : 0 < r
  lower : r/2 ≤ u
  small : r/2 < 1/2
  protect : 1 ≤ F.protect
  column : Site → V →L[ℝ] Space F (r/2) r {0}

namespace Source

variable (S : Source F u r θ V) {B : ℝ}

def place (x : Site) : V →L[ℝ] Space F u r {x} :=
  (includeCell F r S.lower (Finset.Subset.refl {x})).comp ((move F (r/2) r x).comp (S.column x))

theorem place_bound (x : Site) : ‖S.place x‖ ≤ ‖S.column x‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (includeCell_bound _ _)).trans ?_
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (move_bound _))

def product (e : Fin l ≃ ↥Y) : V [×l]→L[ℝ] Space F u r Y :=
  ((layout F S.pos S.lower e).product θ S.protect S.small).compContinuousLinearMap
    (fun i => S.column (e i).val)

theorem product_bound (e : Fin l ≃ ↥Y) (h : ∀ x, ‖S.column x‖ ≤ B) :
    ‖S.product e‖ ≤ Real.exp θ.val * B^l := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le
  · exact ((layout F S.pos S.lower e).norm_product_le θ S.protect S.small).trans_eq
      (layout_cost ..)
  · simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i => ‖S.column (e i).val‖)
        (fun i _ => norm_nonneg _) (fun i _ => h (e i).val)

def chosen (Y : Finset Site) : (l : ℕ) → Y.card = l → V [×l]→L[ℝ] Space F u r Y
  | 1, h =>
    let e := (Finset.equivFinOfCardEq h).symm
    (continuousMultilinearCurryFin1 ℝ V (Space F u r Y)).symm
      ((includeCell F r le_rfl (Finset.singleton_subset_iff.mpr (e 0).property)).comp
        (S.place (e 0).val))
  | 0, h => S.product (Finset.equivFinOfCardEq h).symm
  | _k+2, h => S.product (Register.sorted Y _ h)

theorem chosen_bound (hy : Y.card = l) (h : ∀ x, ‖S.column x‖ ≤ B) :
    ‖S.chosen Y l hy‖ ≤ Real.exp θ.val * B^l := by
  cases l with
  | zero => exact S.product_bound _ h
  | succ k =>
    cases k with
    | zero =>
      simp only [chosen,LinearIsometryEquiv.norm_map,Nat.zero_add,pow_one]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_of_le_one_left (norm_nonneg _) (includeCell_bound _ _)).trans ?_
      exact ((S.place_bound _).trans (h _)).trans (le_mul_of_one_le_left
        ((norm_nonneg _).trans (h 0)) (Real.one_le_exp_iff.mpr θ.nonneg))
    | succ k => exact S.product_bound _ h

end Source

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end

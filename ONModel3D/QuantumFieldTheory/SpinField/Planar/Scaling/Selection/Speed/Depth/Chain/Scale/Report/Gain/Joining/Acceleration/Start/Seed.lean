module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Exact
public import Mathlib.Data.Finset.Powerset

/-! The coefficient of source degree l is indexed by the l-element subsets of the support. Distinct subsets remain separate even when their graphs coincide. -/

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


namespace Source

open Finset

variable (S : Source F u r θ V) {B : ℝ}

def seed (X : Finset Site) : FormalMultilinearSeries ℝ V (N (Token F u r X)) := fun l =>
  ∑ z : ↥(X.powersetCard l),
    (deposit F u r (mem_powersetCard.mp z.property).1).compContinuousMultilinearMap
      (S.chosen z.val l (mem_powersetCard.mp z.property).2)

theorem seed_mem (X : Finset Site) (l : ℕ) (v : Fin l → V) :
    S.seed X l v ∈ grade F u r X l := by
  rw [seed,_root_.sum_apply]
  refine (grade _ _ _ _ _).sum_mem fun z _ => ?_
  exact deposit_mem _ _ (mem_powersetCard.mp z.property).2.le

theorem seed_exact (hy : Y.card = l) (v : Fin l → V) :
    select F u r Y (S.seed Y l v) = S.chosen Y l hy v := by
  let y : ↥(Y.powersetCard l) := ⟨Y,mem_powersetCard.mpr ⟨Finset.Subset.refl Y,hy⟩⟩
  rw [seed,_root_.sum_apply,sum_eq_single_of_mem y (mem_univ _)]
  · exact select_deposit _
  intro z _ h
  exact (h (Subtype.ext (eq_of_subset_of_card_le (mem_powersetCard.mp z.property).1
    (hy.trans (mem_powersetCard.mp z.property).2.symm).le))).elim

theorem seed_bound (hx : X.Nonempty) (h : ∀ x, ‖S.column x‖ ≤ B)
    (hb : 2*Real.exp θ.val ≤ B) (l : ℕ) :
    ‖S.seed X l‖ ≤ B^(X.card+l) := by
  have hp : 0 < B := lt_of_lt_of_le (by positivity) hb
  have hc : ((X.powersetCard l).card:ℝ) ≤ 2^X.card := by
    exact_mod_cast (card_le_card (show X.powersetCard l ⊆ X.powerset from fun _ h =>
      mem_powerset.mpr (mem_powersetCard.mp h).1)).trans_eq (card_powerset _)
  have hw : Real.exp θ.val ≤ Real.exp θ.val ^ X.card :=
    le_self_pow₀ (Real.one_le_exp_iff.mpr θ.nonneg) (card_pos.mpr hx).ne'
  rw [seed,pow_add]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (Real.exp θ.val * B^l) ?_).trans ?_)
  · intro z _
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (deposit_bound _)).trans
      (S.chosen_bound _ h)
  rw [card_univ,Fintype.card_coe,nsmul_eq_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (mul_le_mul hc hw (Real.exp_pos _).le (by positivity)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hb _

end Source

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Polynomial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bound the microscopic source by charging both initial
assemblies and the subset choices to its number of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space point unit)
open Acceleration.Start (includeCell)
open Network.Flow.Slot (price price_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y Z : Finset Site}
    {η θ : Wide} {l k m n : ℕ}

open Finset
open Acceleration.Start (Source)

variable {A V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Source F u r θ V} {J : Site → A → V →L[ℝ] Space F (r/2) r {0}}
    {U : Site → A → Space F (r/2) r {0}} {K : ℝ}

structure Bounded (S : Source F u r θ V) (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U : Site → A → Space F (r/2) r {0}) (K : ℝ) : Prop where
  one : 1 ≤ K
  column : ∀ x, ‖S.column x‖ ≤ K
  entry : ∀ x a, ‖J x a‖ ≤ K
  base : ∀ x a, ‖U x a‖ ≤ K

def allowance (θ : Wide) (K : ℝ) := 2 * (Real.exp θ.val)^2 * K

theorem Bounded.assignment (b : Bounded S J U K) (hy : Y ⊆ X) (h : Y.card = l)
    (c : ↥X → A) :
    ‖assigned S J U hy h c‖ ≤ Real.exp θ.val ^ 2 * K^X.card := by
  let d := splitEquiv A hy c
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  have he := (Append.extend_bound θ S.pos S.lower hy
    (background S U (rest (X \ Y)) d.2)).trans
      (background_bound S U _ _ b.base)
  refine (mul_le_mul he (choice_bound S J d.1 b.column b.entry h)
    (norm_nonneg _) ((norm_nonneg _).trans he)).trans_eq ?_
  rw [mul_mul_mul_comm,← pow_add,card_sdiff_of_subset hy,← h,
    Nat.sub_add_cancel (card_le_card hy),sq]

theorem Bounded.polynomial_bound (b : Bounded S J U K) (hx : X.Nonempty)
    (c : ↥X → A) (l : ℕ) : ‖polynomial S J U c l‖ ≤ allowance θ K ^ X.card := by
  have hp : 0 < K := zero_lt_one.trans_le b.one
  have hc : ((X.powersetCard l).card:ℝ) ≤ 2^X.card := by
    exact_mod_cast (card_le_card (show X.powersetCard l ⊆ X.powerset from fun _ h =>
      mem_powerset.mpr (mem_powersetCard.mp h).1)).trans_eq (card_powerset _)
  have hw : Real.exp θ.val ^ 2 ≤ (Real.exp θ.val ^ 2)^X.card :=
    le_self_pow₀ (one_le_pow₀ (Real.one_le_exp_iff.mpr θ.nonneg)) (card_pos.mpr hx).ne'
  rw [polynomial,allowance,mul_pow,mul_pow]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (Real.exp θ.val ^ 2 * K^X.card) ?_).trans ?_)
  · intro y _
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) stamp_bound).trans
      (b.assignment _ _ _)
  rw [card_univ,Fintype.card_coe,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hc hw (by positivity) (by positivity))
    (by positivity)

theorem Bounded.cost (b : Bounded S J U K) (hx : X.Nonempty)
    (D : Bare F u r X η θ B) (hb : allowance θ K ≤ B) (c : ↥X → A) :
    Cost (D.recipe S) (initial S J U c) X.card (Acceleration.Start.factor B (θ.val-η.val)) := by
  have he := Real.one_le_exp_iff.mpr θ.nonneg
  have hk : K ≤ B := (le_mul_of_one_le_left (zero_le_one.trans b.one)
    (one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ he))).trans hb
  have ht : 2 * Real.exp θ.val ≤ B := by
    refine le_trans ?_ hb
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ he (by decide : 2 ≠ (0:ℕ)))
      zero_le_two).trans (le_mul_of_one_le_right (by positivity) b.one)
  have hd := D.cost_recipe S hx (fun x => (b.column x).trans hk) ht
  have hf := zero_lt_one.trans_le hd.one
  refine ⟨hd,fun l m => ?_⟩
  unfold initial
  split
  · have := sub_pos.mpr D.room
    have hb' : B ≤ Acceleration.Start.factor B (θ.val-η.val) :=
      le_mul_of_one_le_left (zero_le_one.trans D.one) (le_add_of_nonneg_right (by positivity))
    refine (b.polynomial_bound hx c l).trans ?_
    have hp := zero_lt_one.trans_le b.one
    exact (pow_le_pow_left₀ (by unfold allowance; positivity) (hb.trans hb') _).trans
      ((pow_le_pow_right₀ hd.one (Nat.le_add_right _ _)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀
          (one_le_mul_of_one_le_of_one_le one_le_two hd.one))))
  · rw [norm_zero]
    positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end

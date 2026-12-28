module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.After

/-! Discard sites with a deficient ordinary row at the stopping time.
The two affected portions of the double sum are paid with the
ordinary row upper bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open MeasureTheory NonGaussian.Bridge Chain
open Scaling.Thermal.Length.Weak.Loss (damage damage_continuous)

variable {I E α β : Type} [Fintype I] [Fintype E] [DecidableEq α]
    (G : NonGaussian.Bridge.Graph I E) {q r : I → ℝ} {T U : Finset α}
    (P : α → I) {C : ℝ}

theorem discard (hr : r ≤ q) (hu : U ⊆ T)
    (hc : ∀ i ∈ T, ∑ j ∈ T, response G q (P i) (P j) ≤ C) :
    damage G q T P r ≤ damage G q U P r + 2 * ((T \ U).card:ℝ) * C := by
  let f (i j : α) := response G q (P i) (P j) - response G r (P i) (P j)
  have hf (i j) : f i j = f j i := by
    unfold f
    rw [response_comm G q,response_comm G r]
  have he (i) : (∑ j ∈ T \ U, f i j) = (∑ j ∈ T, f i j) - ∑ j ∈ U, f i j :=
    eq_sub_of_add_eq (Finset.sum_sdiff hu)
  have h₁ : (∑ i ∈ T \ U, ∑ j ∈ T, f i j) ≤ ((T \ U).card:ℝ) * C := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi => le_trans ?_ (hc i (Finset.mem_sdiff.mp hi).1)
    exact Finset.sum_le_sum fun _ _ => sub_le_self _ (response_nonneg ..)
  have h₂ : (∑ i ∈ U, ∑ j ∈ T \ U, f i j) ≤ ((T \ U).card:ℝ) * C := by
    rw [Finset.sum_comm]
    refine le_trans ?_ h₁
    refine Finset.sum_le_sum fun i _ => le_trans (le_of_eq ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg hu (f := f i)
        (fun _ _ _ => sub_nonneg.mpr (response_mono G hr _ _)))
    exact Finset.sum_congr rfl fun j _ => hf j i
  rw [eq_sub_of_add_eq (Finset.sum_sdiff (f := fun i => ∑ j ∈ T, f i j) hu)] at h₁
  simp only [he,Finset.sum_sub_distrib] at h₂
  change (∑ i ∈ T, ∑ j ∈ T, f i j) ≤ (∑ i ∈ U, ∑ j ∈ U, f i j) + _
  linarith only [h₁,h₂]

variable [DecidableEq I] {p : I → ℝ} {L : ℝ}

theorem stopped (hq : 0 ≤ q) (hu : U ⊆ T)
    (hc : ∀ i ∈ T, ∑ j ∈ T, response G q (P i) (P j) ≤ C)
    (hp : damage G p T P q ≤ L) (y v : I) :
    see G q y v (damage G p T P) ≤
      response G q y v * (L + 2 * ((T \ U).card:ℝ) * C) + loss G q U P y v := by
  let a := L + 2 * ((T \ U).card:ℝ) * C
  have he (r : I → ℝ) : damage G p T P r = damage G p T P q + damage G q T P r := by
    simp only [damage, ← Finset.sum_add_distrib, sub_add_sub_cancel]
  have hs := see_mono G hq y v (F := damage G p T P)
    (H := fun r => a + damage G q U P r) (damage_continuous ..)
    (continuous_const.add (damage_continuous ..)) (fun r _ hr => by
      rw [he]
      exact (add_le_add hp (discard G P hr hu hc)).trans_eq (by unfold a; ring))
  refine hs.trans_eq ?_
  have ha : Continuous (fun _ : I → ℝ => a) := continuous_const
  rw [see, integral_add (integrable_end G hq _ _ ha) (integrable_end G hq _ _
    (damage_continuous G q U P))]
  exact congrArg (· + loss G q U P y v) (see_const G hq y v a)

theorem stopped_sum (hq : 0 ≤ q) (hu : U ⊆ T)
    (hc : ∀ i ∈ T, ∑ j ∈ T, response G q (P i) (P j) ≤ C)
    (hp : damage G p T P q ≤ L) (y : I) (F : Finset β) (Q : β → I)
    {M : ℝ} (hm : ∀ i ∈ U, ∑ v ∈ F, response G q (P i) (Q v) ≤ M) :
    (∑ v ∈ F, see G q y (Q v) (damage G p T P)) ≤
      (∑ v ∈ F, response G q y (Q v)) * (L + 2 * ((T \ U).card:ℝ) * C) +
      (U.card:ℝ) * M * ∑ i ∈ U, response G q y (P i) := by
  refine (Finset.sum_le_sum fun _ _ => stopped G P hq hu hc hp _ _).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  exact add_le_add le_rfl (after_sum G U P y hq F Q hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

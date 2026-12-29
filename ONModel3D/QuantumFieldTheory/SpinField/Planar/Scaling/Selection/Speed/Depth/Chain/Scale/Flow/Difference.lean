module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Change.Array
import Mathlib.Tactic.Ring

/-! One conditional step is stable in the input probability rows
and in their signed velocities. The latter estimate keeps the
error from changing the old private law separate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private

open Recovery.Layer.Match Recovery.Letter
open UniqueCFT.Report (Law)

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I]

theorem differential_abs_le (p : I → Law A) (v : I → A → ℝ) (f : (I → A) → ℝ)
    (hf : ∀ y, |f y| ≤ 1) :
    |differential p v f| ≤ ∑ i, ∑ a, |v i a| := by
  unfold differential
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_))
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) ((Law.array p).abs_mean_bound fun _ => hf _)

theorem differential_difference (p q : I → Law A) (v w : I → A → ℝ) (f : (I → A) → ℝ)
    (hf : ∀ y, |f y| ≤ 1) :
    |differential p v f - differential q w f| ≤
      (∑ i, ∑ a, |v i a - w i a|) + (∑ i, ∑ a, |w i a|)*(∑ i, Draw.variation (p i) (q i)) := by
  let F (r : I → Law A) (i : I) (a : A) := (Law.array r).mean (fun y => f (Function.update y i a))
  let D := ∑ i, Draw.variation (p i) (q i)
  have hF (i : I) (a : A) : |F p i a| ≤ 1 :=
    (Law.array p).abs_mean_bound fun _ => hf _
  have hgap (i : I) (a : A) : |F p i a - F q i a| ≤ D := by
    have hb := Noise.mean_gap (Law.array p) (Law.array q) (fun y => f (Function.update y i a))
      (C := 1) (fun _ => hf _)
    rw [one_mul] at hb
    exact hb.trans (Change.array_le p q)
  have hterm (i : I) (a : A) :
      |v i a * F p i a - w i a * F q i a| ≤ |v i a - w i a| + |w i a| * D := by
    rw [show v i a * F p i a - w i a * F q i a =
      (v i a-w i a)*F p i a + w i a*(F p i a-F q i a) by ring]
    exact (abs_add_le _ _).trans (by
      simp only [abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (hF i a))
        (mul_le_mul_of_nonneg_left (hgap i a) (abs_nonneg _)))
  change |(∑ i, ∑ a, v i a * F p i a) - (∑ i, ∑ a, w i a * F q i a)| ≤
    (∑ i, ∑ a, |v i a-w i a|) + (∑ i, ∑ a, |w i a|)*D
  simp only [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, ∑ a, (|v i a-w i a| + |w i a| * D) :=
      Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => hterm i a)
    _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow

open Recovery.Layer.Band (Tree)
open Recovery.Layer.Band.Tree (child)
open Recovery.Layer.Match Recovery.Letter
open UniqueCFT.Report (Law)
open Gain.Private (differential_abs_le differential_difference)

variable {A : Type} [Fintype A] {m : ℕ}

theorem push_variation (K : Site → Word A m → Law A) (P Q : Site → Law A) (i : Site) :
    Draw.variation (Tree.push K P i) (Tree.push K Q i) ≤
      ∑ j : ↥(box m), Draw.variation (P (child m i j)) (Q (child m i j)) := by
  simp only [Draw.variation,Tree.push,Law.bind_mass,Law.mean,← Finset.sum_sub_distrib,← sub_mul]
  refine (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul,abs_of_pos (Law.positive _ _)]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,Law.total,mul_one]
  exact Change.array_le _ _

theorem push_step_variation (K : Site → Word A m → Law A) (P Q : Site → Law A) (n : ℕ) (i : Site) :
    Draw.variation ((Tree.push K)^[n+1] P i) ((Tree.push K)^[n+1] Q i) ≤
      ∑ j : ↥(box m), Draw.variation ((Tree.push K)^[n] P (child m i j))
        ((Tree.push K)^[n] Q (child m i j)) := by
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
  exact push_variation K _ _ i

theorem drive_step_bound (K : Site → Word A m → Law A) (P : Site → Law A) (V : Site → A → ℝ)
    (n : ℕ) (i : Site) :
    (∑ a, |drive K P V (n+1) i a|) ≤
      (Fintype.card A:ℝ) * (∑ j : ↥(box m), ∑ a, |drive K P V n (child m i j) a|) := by
  simp only [drive]
  refine (Finset.sum_le_sum fun a _ => differential_abs_le _ _ _
    (fun y => (abs_of_pos ((K i y).positive a)).trans_le ((K i y).le_one a))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem drive_step_difference (K : Site → Word A m → Law A) (P Q : Site → Law A)
    (V W : Site → A → ℝ) (n : ℕ) (i : Site) :
    (∑ a, |drive K P V (n+1) i a - drive K Q W (n+1) i a|) ≤
      (Fintype.card A:ℝ) * ((∑ j : ↥(box m), ∑ a,
        |drive K P V n (child m i j) a - drive K Q W n (child m i j) a|) +
        (∑ j : ↥(box m), ∑ a, |drive K Q W n (child m i j) a|) *
          ∑ j : ↥(box m), Draw.variation ((Tree.push K)^[n] P (child m i j))
            ((Tree.push K)^[n] Q (child m i j))) := by
  simp only [drive]
  refine (Finset.sum_le_sum fun a _ => differential_difference _ _ _ _ _
    (fun y => (abs_of_pos ((K i y).positive a)).trans_le ((K i y).le_one a))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow
end

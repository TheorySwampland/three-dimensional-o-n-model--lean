module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Tail
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! A polynomially growing sequence of cuts yields bounds for all
finite moments of the relative density. The residual price enters only
linearly, with a summable weight independent of the cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density

open Finset Filter
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Classical Topology

variable {Ω : Type} [Fintype Ω] {w r : Ω → ℝ} {k d p : ℕ} {C B : ℝ}

def order (d p : ℕ) := (d+1)*p+2
def cost (C : ℝ) (d p : ℕ) := ((C+1)*2^(d+1))^p

theorem jump (hc : 0 ≤ C) (d n p : ℕ) :
    cut C d (n+1) ^ p * stageWeight 2 n ≤ cost C d p * stageWeight (order d p) n := by
  unfold order cost cut
  rw [weight_mul ((d+1)*p) 2,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (weight_nonneg ..)
  unfold stageWeight
  rw [pow_mul,← mul_pow,mul_assoc,← mul_pow]
  gcongr
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) n]

def trunc (w r : Ω → ℝ) (t : ℝ) (p : ℕ) :=
  ∑ x, w x * (min |r x| t)^p

theorem step (h : Estimate w r (order d p) d C B) (hw : ∀ x, 0 ≤ w x) (hc : 0 ≤ C)
    (n : ℕ) : trunc w r (cut C d (n+1)) p - trunc w r (cut C d n) p ≤
      cost C d p * B * (1/((n:ℝ)+1)^2) := by
  let t := cut C d n
  let T := cut C d (n+1)
  have hT := zero_le_one.trans (cut_pos hc d (n+1))
  have ht := zero_le_one.trans (cut_pos hc d n)
  refine le_trans (b := T^p * ∑ x ∈ large r t, w x) ?_ ?_
  · rw [trunc,trunc,← sum_sub_distrib,mul_sum,large,sum_filter]
    refine sum_le_sum fun x _ => ?_
    split
    · refine (sub_le_self _ (mul_nonneg (hw x) (pow_nonneg (le_min (abs_nonneg _) ht) _))).trans ?_
      rw [mul_comm (T^p)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_min (abs_nonneg _) hT)
        (min_le_right ..) _) (hw x)
    rw [sub_nonpos,min_eq_left (show |r x| ≤ cut C d n from le_of_not_gt ‹_›)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_min (abs_nonneg _) hT)
      (min_le_left ..) _) (hw x)
  rw [mul_one_div,le_div_iff₀ (by positivity),mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (jump hc d n p) (sum_nonneg fun x _ => hw x)).trans
    ((mul_assoc ..).le.trans (mul_le_mul_of_nonneg_left (tail_bound h hw hc n)
      (show 0 ≤ cost C d p by unfold cost; positivity)))

def series := ∑' n : ℕ, 1/((n:ℝ)+1)^2

theorem finite : Summable fun n : ℕ => 1/((n:ℝ)+1)^2 := by
  simpa only [Nat.cast_add,Nat.cast_one] using ((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (show 1 < (2:ℕ) by decide)))

theorem all_moments (h : Estimate w r (order d p) d C B)
    (hw : ∀ x, 0 ≤ w x) (hm : ∑ x, w x = 1) (hc : 0 ≤ C) (hb : 0 ≤ B) :
    ∑ x, w x * |r x|^p ≤ (C+1)^p + cost C d p * B * series := by
  have ht (x) : ∀ᶠ n in atTop, |r x| ≤ cut C d n := by
    obtain ⟨N,hN⟩ := exists_nat_ge |r x|
    filter_upwards [eventually_ge_atTop N] with n hn
    refine hN.trans ((Nat.cast_le.mpr hn).trans ?_)
    refine (le_add_of_nonneg_right zero_le_one).trans ?_
    refine le_trans (b := stageWeight 1 n) (by simp [stageWeight]) ?_
    exact (weight_le (Nat.succ_le_succ (Nat.zero_le d)) _).trans
      (le_mul_of_one_le_left (weight_nonneg ..) (le_add_of_nonneg_left hc))
  obtain ⟨N,hN⟩ := (eventually_all.mpr ht).exists
  have h₀ : trunc w r (cut C d 0) p ≤ (C+1)^p := by
    simp only [trunc,cut,Nat.cast_zero,stageWeight,zero_add,one_pow,mul_one]
    calc
      _ ≤ ∑ x, w x * (C+1)^p := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (le_min (abs_nonneg _) (by positivity)) (min_le_right ..) _) (hw x)
      _ = _ := by rw [← sum_mul,hm,one_mul]
  have hN' : trunc w r (cut C d N) p = ∑ x, w x * |r x|^p := by
    simp only [trunc,min_eq_left (hN _)]
  rw [← hN']
  have he := sum_le_sum (s := range N) (fun n _ => step h hw hc n)
  rw [sum_range_sub (fun i => trunc w r (cut C d i) p),← mul_sum] at he
  refine (sub_le_iff_le_add'.mp he).trans (add_le_add h₀ ?_)
  exact mul_le_mul_of_nonneg_left (finite.sum_le_tsum _ (fun _ _ => by positivity))
    (mul_nonneg (by unfold cost; positivity) hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density
end

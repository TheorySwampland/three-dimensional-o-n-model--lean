module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Splice
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Positivity

/-! Averaging a finite report over its interior leaves a function of
the surrounding letters and contracts its absolute moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Reference Meet.Reading
open Meet.Taylor (table)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A]
    {p : Letters A} {k : ℕ}

def border (p : Letters A) (W S : Finset Site) (F : (↥W → A) → ℝ) (z : ↥(W \ S) → A) : ℝ :=
  ∑ y : ↥W → A with project sdiff_subset y = z, inside p W S y * F y

variable [MeasurableSingletonClass A]

private theorem inside_total (hp : ∀ B x, 0 < entries p B x)
    (W S : Finset Site) (z : ↥(W \ S) → A) :
    (∑ y : ↥W → A with project sdiff_subset y = z, inside p W S y) = 1 := by
  have hf := fiber p.toMeasure (sdiff_subset : W \ S ⊆ W) z
  change (∑ y : ↥W → A with project sdiff_subset y = z, entries p W y) =
    entries p (W \ S) z at hf
  calc
    _ = (∑ y : ↥W → A with project sdiff_subset y = z, entries p W y) / entries p (W \ S) z := by
      rw [sum_div]
      exact sum_congr rfl fun y hy => by rw [inside, (mem_filter.mp hy).2]
    _ = 1 := by rw [hf, div_self (hp _ _).ne']

private theorem border_jensen (hp : ∀ B x, 0 < entries p B x) {W S : Finset Site}
    (F : (↥W → A) → ℝ) (z : ↥(W \ S) → A) :
    |border p W S F z| ^ k ≤
      ∑ y : ↥W → A with project sdiff_subset y = z, inside p W S y * |F y| ^ k := by
  let t := univ.filter fun y : ↥W → A => project sdiff_subset y = z
  have hn (y : ↥W → A) : 0 ≤ inside p W S y := (div_pos (hp _ _) (hp _ _)).le
  have ha : |border p W S F z| ≤ ∑ y ∈ t, inside p W S y * |F y| := by
    refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun y _ => ?_)
    rw [abs_mul, abs_of_nonneg (hn y)]
  have hj := (convexOn_pow (𝕜 := ℝ) k).map_sum_le (t := t) (w := inside p W S)
    (p := fun y => |F y|) (fun y _ => hn y) (inside_total hp W S z)
    (fun y _ => abs_nonneg (F y))
  exact (pow_le_pow_left₀ (abs_nonneg _) ha k).trans (by simpa only [smul_eq_mul] using hj)

theorem border_moment (hp : ∀ B x, 0 < entries p B x) (W S : Finset Site)
    (_hk : 0 < k) (F : (↥W → A) → ℝ) :
    (table p hp (W \ S)).mean (fun z => |border p W S F z| ^ k) ≤
      (table p hp W).mean (fun y => |F y| ^ k) := by
  change (∑ z, entries p (W \ S) z * |border p W S F z| ^ k) ≤ ∑ y, entries p W y * |F y| ^ k
  calc
    _ ≤ ∑ z : ↥(W \ S) → A, entries p (W \ S) z *
        ∑ y : ↥W → A with project sdiff_subset y = z, inside p W S y * |F y| ^ k :=
      sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (border_jensen hp F z) (hp _ _).le
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ)
        (g := project (A := A) (sdiff_subset : W \ S ⊆ W)) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun z _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y hy => ?_
      rw [inside, (mem_filter.mp hy).2, ← mul_assoc, ← mul_div_assoc,
        mul_div_cancel_left₀ _ (hp _ _).ne']

theorem border_loss (hp : ∀ B x, 0 < entries p B x) (W S : Finset Site)
    (hk : 0 < k) (F : (↥W → A) → ℝ) (z : ↥(W \ S) → A) (u : ℝ) :
    (∑ y : ↥W → A with project sdiff_subset y = z, inside p W S y * |F y - border p W S F z| ^ k) ≤
      (2 : ℝ) ^ (k + 1) *
        ∑ y : ↥W → A with project sdiff_subset y = z, inside p W S y * |F y - u| ^ k := by
  let t := univ.filter fun y : ↥W → A => project sdiff_subset y = z
  let a := border p W S F z
  have hd : border p W S (fun y => F y - u) z = a - u := by
    unfold a
    simp only [border, mul_sub, sum_sub_distrib, ← sum_mul, inside_total hp W S z, one_mul]
  have hj := border_jensen (k := k) hp (fun y => F y - u) z
  rw [hd] at hj
  have hpoint (y : ↥W → A) : |F y - a| ^ k ≤ (2 : ℝ) ^ k * (|F y - u| ^ k + |a - u| ^ k) := by
    have ha : |F y - a| ≤ |F y - u| + |a - u| := by
      simpa only [sub_sub_sub_cancel_right] using abs_sub (F y - u) (a - u)
    refine ((pow_le_pow_left₀ (abs_nonneg _) ha k).trans
      (add_pow_le (abs_nonneg _) (abs_nonneg _) k)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_lt hk Nat.one_pos).le) (by positivity)
  calc
    _ ≤ ∑ y ∈ t, inside p W S y * ((2 : ℝ) ^ k * (|F y - u| ^ k + |a - u| ^ k)) :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpoint y) (div_pos (hp _ _) (hp _ _)).le
    _ = (2 : ℝ) ^ k * ((∑ y ∈ t, inside p W S y * |F y - u| ^ k) + |a - u| ^ k) := by
      simp only [mul_left_comm (inside p W S _) ((2 : ℝ) ^ k), ← mul_sum, mul_add,
        sum_add_distrib, ← sum_mul, show (∑ y ∈ t, inside p W S y) = 1 from inside_total hp W S z,
        one_mul]
    _ ≤ (2 : ℝ) ^ (k + 1) * ∑ y ∈ t, inside p W S y * |F y - u| ^ k := by
      rw [pow_succ, mul_assoc, two_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hj) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end

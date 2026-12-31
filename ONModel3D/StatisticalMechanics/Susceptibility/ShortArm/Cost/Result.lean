module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cost.Point
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Split
import Mathlib.Tactic

/-! Removing the endpoint amplitudes from the internal one-arm test.
The only error is a union bound over weak open bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cost

open Finset ShortArm.Flag Classical

variable {N : ℕ+} {β d : ℝ} {r : ℕ} {x : Site} {S : Finset Site}
    {B : Finset Bond} {t : Site → ℝ}

theorem weak_bound (hβ : 0 ≤ β) (hd : 0 < d) (ht : ∀ x, |t x| ≤ 1) (B : Finset Bond) :
    draw β B t (fun A => ∑ e ∈ weak B t d, if e ∈ A then 1 else 0) ≤
      B.card * (2 * β * d) := by
  rw [draw_sum β B t (weak B t d) (fun e A => if e ∈ A then 1 else 0)]
  refine (sum_le_sum (g := fun _ => 2 * β * d) fun e he => ?_).trans ?_
  · rw [draw_open (mem_filter.mp he).1]
    exact prob_le hβ hd ht he
  · rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le ..)) (by positivity)

theorem draw_arm (hβ : 0 ≤ β) (hd : 0 < d) (hx : x ∉ S) (ht : ∀ x, |t x| ≤ 1)
    (B : Finset Bond) :
    draw β B t (arm x S) ≤ B.card * (2 * β * d) + (d^2)⁻¹ *
      ∑ y ∈ S, |t x| * |t y| * draw β B t (fun A => if conn A x y then 1 else 0) := by
  let F (A : Finset Bond) := ∑ e ∈ weak B t d, if e ∈ A then (1:ℝ) else 0
  let G (y : Site) (A : Finset Bond) := if conn A x y then (1:ℝ) else 0
  let H (y : Site) (A : Finset Bond) := |t x| * |t y| * G y A
  have hA : draw β B t (arm x S) ≤
      draw β B t (fun A => F A + (d^2)⁻¹ * ∑ y ∈ S, H y A) :=
    draw_mono hβ fun _ hAB => arm_le hd hx hAB t
  refine hA.trans ?_
  rw [draw_add, draw_mul, draw_sum β B t S H]
  refine add_le_add (weak_bound hβ hd ht B) (le_of_eq (congrArg ((d^2)⁻¹ * ·) ?_))
  exact sum_congr rfl fun y _ => draw_mul β B t (|t x| * |t y|) (G y)

theorem reach_le (hβ : 0 ≤ β) (hd : 0 < d) (hx : x ∉ Wire.wall r)
    (a : Fin N) (σ : Pattern N (box r)) :
    Flag.reach β a r x σ ≤ 6 * β * ((box r).card + 1 : ℝ) * d +
      (d^2)⁻¹ * ∑ y ∈ Wire.wall r, |axis a σ x| * |axis a σ y| *
        test β a (box r) (fun A => if conn A x y then 1 else 0) σ := by
  refine (draw_arm hβ hd hx (abs_axis a σ) (bonds (box r))).trans (add_le_add ?_ le_rfl)
  have hc : ((bonds (box r)).card : ℝ) ≤ (box r).card * (3 : ℝ) := by
    exact_mod_cast card_bonds (box r)
  have ht := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2 * β * d)
  linarith only [ht, mul_nonneg hβ hd.le]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cost
end

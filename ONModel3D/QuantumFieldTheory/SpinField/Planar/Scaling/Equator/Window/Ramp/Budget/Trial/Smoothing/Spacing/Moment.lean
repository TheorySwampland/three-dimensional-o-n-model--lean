module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing.Gradient
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Replace the supremum of the weighted mirror norms by a single
sum over radii. This sum is taken before summing over a partition,
so no common maximizing radius is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Stress.Fixed
open Stress.Fixed.Shell (mirror mirror_nonneg)
open Plan.Scale (State Growth)
open Finset
open Stress.Fixed.Construction.Displacement (InBox mirror_antitone)

variable {ν : State} {r s b n k h l : ℕ} {B C α : ℝ} {u : Site}
    {ι : Type} [Fintype ι] {X : ι → Observable}

def moment (ν : State) (r k n : ℕ) (F : Observable) :=
  ∑ i ∈ range n, ((i:ℝ)+1)^2 * mirror ν F (max (k*r) (i+1))

theorem moment_nonneg (ν : State) (r k n : ℕ) (F : Observable) :
    0 ≤ moment ν r k n F :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (mirror_nonneg ..)

private theorem cubic (n : ℕ) :
    (n:ℝ)^3 ≤ 3 * ∑ i ∈ range n, ((i:ℝ)+1)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem moment_lower {F : Observable} (hν : IsFreeBoundaryState betaChi ν)
    (hf : InBox ν r F) (hk : 1 ≤ k) (hl : k*r ≤ h) (hn : h ≤ n) :
    (h:ℝ)^3 * mirror ν F h ≤ 3 * moment ν r k n F := by
  apply (mul_le_mul_of_nonneg_right (cubic h) (mirror_nonneg ν F h)).trans
  rw [mul_assoc,sum_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  unfold moment
  refine le_trans (sum_le_sum fun i hi => ?_)
    (sum_le_sum_of_subset_of_nonneg (range_mono hn)
      (fun _ _ _ => mul_nonneg (sq_nonneg _) (mirror_nonneg ..)))
  exact mul_le_mul_of_nonneg_left (mirror_antitone hν hf
    ((Nat.le_mul_of_pos_left r hk).trans (le_max_left ..))
    (max_le hl (mem_range.mp hi))) (sq_nonneg _)

private theorem round (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h/a) :
    (h:ℝ) ≤ 2 * a * ((h/a:ℕ):ℝ) := by
  have h₁ := Nat.mod_lt h ha
  have h₂ := Nat.mod_add_div h a
  have h₃ := Nat.le_mul_of_pos_right a hh
  exact_mod_cast (show h ≤ 2*a*(h/a) by rw [mul_assoc]; omega)

def taper (b : ℕ) : ℝ :=
  cost b * (2 * ((2^b:ℕ):ℝ))^3 * 3

theorem taper_pos (b : ℕ) : 0 < taper b := by
  have := cost_pos b
  unfold taper
  positivity

theorem charge {F : Observable} {R : ℕ} (hν : IsFreeBoundaryState betaChi ν)
    (hf : InBox ν r F) (hu : u ∈ box s) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hs : r+b*s ≤ R) (hl : 8*R ≤ h / 2^b) (h₀ : k*r ≤ h / 2^b) (hn : h ≤ n) :
    (h:ℝ)^(b+3) * mirror ν (jump u b F) h ≤
      taper b * (R:ℝ)^b * moment ν r k n F := by
  let m := h / 2^b
  have hm : 1 ≤ m := (Nat.mul_pos hk hr).trans_le h₀
  have ha := pow_le_pow_left₀ (Nat.cast_nonneg _) (round (2^b) h
    (one_le_pow₀ one_le_two) hm) 3
  have hc := cost_pos b
  have hb := moment_lower hν hf hk h₀ ((Nat.div_le_self _ _).trans hn)
  rw [add_comm b 3,pow_add,mul_assoc]
  refine (mul_le_mul ha (gradient hν hf hu hr hs hl)
    (mul_nonneg (by positivity) (mirror_nonneg ..)) (by positivity)).trans ?_
  unfold taper
  calc
    _ = cost b * (2 * ((2^b:ℕ):ℝ))^3 * (R:ℝ)^b *
        ((m:ℝ)^3 * mirror ν F m) := by unfold m; ring
    _ ≤ cost b * (2 * ((2^b:ℕ):ℝ))^3 * (R:ℝ)^b *
        (3 * moment ν r k n F) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing
end

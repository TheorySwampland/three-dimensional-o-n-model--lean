module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Definition
import Mathlib.Tactic

/-! Conditional on the spin coordinates, each internal bond receives
one independent Bernoulli mark. The test only sees subsets of the
sampled edge set. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag

open ExternalField.Decay (target)

variable {β c : ℝ} {B A : Finset Bond} {t : Site → ℝ} {e : Bond} {F G : Finset Bond → ℝ}

theorem arm_nonneg (x : Site) (S : Finset Site) (A : Finset Bond) : 0 ≤ arm x S A := by
  unfold arm
  split <;> norm_num

theorem arm_le_one (x : Site) (S : Finset Site) (A : Finset Bond) : arm x S A ≤ 1 := by
  unfold arm
  split <;> norm_num

theorem prob_nonneg (hβ : 0 ≤ β) (t : Site → ℝ) (e : Bond) : 0 ≤ prob β t e := by
  rw [prob,sub_nonneg,Real.exp_le_one_iff,neg_nonpos]
  exact mul_nonneg (by positivity) (le_max_right ..)

theorem prob_le_one (β : ℝ) (t : Site → ℝ) (e : Bond) : prob β t e ≤ 1 :=
  sub_le_self _ (Real.exp_pos _).le

theorem prob_zero (β : ℝ) (h : t e.1 * t (target e) ≤ 0) : prob β t e = 0 := by
  rw [prob,max_eq_right h,mul_zero,neg_zero,Real.exp_zero,sub_self]

theorem weight_nonneg (hβ : 0 ≤ β) (B : Finset Bond) (t : Site → ℝ) (A : Finset Bond) :
    0 ≤ weight β B t A := by
  refine Finset.prod_nonneg fun e _ => ?_
  split
  · exact prob_nonneg hβ t e
  exact sub_nonneg.mpr (prob_le_one β t e)

theorem open_pos (_hβ : 0 ≤ β) (h : weight β B t A ≠ 0) (he : e ∈ B) (ha : e ∈ A) :
    0 < t e.1 * t (target e) := by
  by_contra! hn
  exact h (Finset.prod_eq_zero he ((ite_eq_left ha).trans (prob_zero β hn)))

theorem weight_eq (h : A ⊆ B) (β : ℝ) (t : Site → ℝ) :
    weight β B t A = (∏ e ∈ A, prob β t e) * ∏ e ∈ B \ A, (1 - prob β t e) := by
  rw [weight,← Finset.prod_sdiff h,mul_comm]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun _ hx => ite_eq_left hx)
    (Finset.prod_congr rfl fun _ hx => ite_eq_right (Finset.mem_sdiff.mp hx).2)

theorem weight_sum (β : ℝ) (B : Finset Bond) (t : Site → ℝ) :
    ∑ A ∈ B.powerset, weight β B t A = 1 := by
  refine Eq.trans (Finset.sum_congr rfl fun A hA =>
    weight_eq (Finset.mem_powerset.mp hA) β t) ?_
  rw [← Finset.prod_add (prob β t) (fun e => 1 - prob β t e) B]
  simp

theorem draw_zero (β : ℝ) (B : Finset Bond) (t : Site → ℝ) :
    draw β B t (fun _ => 0) = 0 := by simp [draw]

theorem draw_const (β : ℝ) (B : Finset Bond) (t : Site → ℝ) (c : ℝ) :
    draw β B t (fun _ => c) = c := by
  rw [draw,← Finset.sum_mul,weight_sum,one_mul]

theorem draw_one (β : ℝ) (B : Finset Bond) (t : Site → ℝ) :
    draw β B t (fun _ => 1) = 1 := draw_const ..

theorem draw_add (β : ℝ) (B : Finset Bond) (t : Site → ℝ) (F G : Finset Bond → ℝ) :
    draw β B t (fun A => F A + G A) = draw β B t F + draw β B t G := by
  simp only [draw,mul_add,Finset.sum_add_distrib]

theorem draw_sub (β : ℝ) (B : Finset Bond) (t : Site → ℝ) (F G : Finset Bond → ℝ) :
    draw β B t (fun A => F A - G A) = draw β B t F - draw β B t G := by
  simp only [draw,mul_sub,Finset.sum_sub_distrib]

theorem draw_mul (β : ℝ) (B : Finset Bond) (t : Site → ℝ) (c : ℝ) (F : Finset Bond → ℝ) :
    draw β B t (fun A => c * F A) = c * draw β B t F := by
  simp only [draw,Finset.mul_sum,mul_left_comm c]

theorem draw_sum {ι : Type*} (β : ℝ) (B : Finset Bond) (t : Site → ℝ) (S : Finset ι)
    (F : ι → Finset Bond → ℝ) :
    draw β B t (fun A => ∑ i ∈ S, F i A) = ∑ i ∈ S, draw β B t (F i) := by
  simp only [draw,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem draw_congr (h : ∀ A ⊆ B, F A = G A) : draw β B t F = draw β B t G :=
  Finset.sum_congr rfl fun A hA => congrArg (weight β B t A * ·) (h A (Finset.mem_powerset.mp hA))

theorem draw_nonneg (hβ : 0 ≤ β) (h : ∀ A ⊆ B, 0 ≤ F A) : 0 ≤ draw β B t F :=
  Finset.sum_nonneg fun A hA => mul_nonneg (weight_nonneg hβ _ _ _) (h A (Finset.mem_powerset.mp hA))

theorem draw_mono (hβ : 0 ≤ β) (h : ∀ A ⊆ B, F A ≤ G A) : draw β B t F ≤ draw β B t G :=
  Finset.sum_le_sum fun A hA =>
    mul_le_mul_of_nonneg_left (h A (Finset.mem_powerset.mp hA)) (weight_nonneg hβ _ _ _)

theorem draw_le (hβ : 0 ≤ β) (h : ∀ A ⊆ B, F A ≤ c) : draw β B t F ≤ c :=
  (draw_mono (t := t) (G := fun _ => c) hβ h).trans_eq (draw_const ..)

theorem draw_le_one (hβ : 0 ≤ β) (h : ∀ A ⊆ B, F A ≤ 1) : draw β B t F ≤ 1 := draw_le hβ h

theorem abs_draw_le (hβ : 0 ≤ β) (h : ∀ A ⊆ B, |F A| ≤ c) : |draw β B t F| ≤ c := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  rw [← draw_const β B t c]
  exact Finset.sum_le_sum fun A hA => by
    rw [abs_mul,abs_of_nonneg (weight_nonneg hβ B t A)]
    exact mul_le_mul_of_nonneg_left (h A (Finset.mem_powerset.mp hA)) (weight_nonneg hβ _ _ _)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag

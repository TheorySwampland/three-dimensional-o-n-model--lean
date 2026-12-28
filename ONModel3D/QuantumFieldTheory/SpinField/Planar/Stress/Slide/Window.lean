module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Backward
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Returning a vanishing interval to the origin

A difference of order m with step d consumes at most a fixed multiple of
m d of the normal gap. On a proportional gap use the same finite number
of overlapping windows for every order. First fix the order and then
let the mesh index tend to infinity.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide

open Filter
open scoped Topology

variable {n w : ℕ → ℕ} {f : ℕ → ℕ → ℝ} {C : ℝ} {P K : ℕ}

/-- A discrete analytic bound. Each step of the difference uses a strip
of width K d from the available gap. -/
def GeometricDifferences (f : ℕ → ℕ → ℝ) (w : ℕ → ℕ) (K : ℕ) (C : ℝ) : Prop :=
  ∀ᶠ j in atTop, ∀ m d t : ℕ, 0 < m → 0 < d → K * (m * d) ≤ w j →
    |(fwdDiff 1)^[m] (fun l => f j (t + l * d)) 0| ≤ C * (1 / 16) ^ m

private def Window (f : ℕ → ℕ → ℝ) (n : ℕ → ℕ) (P k : ℕ) : Prop :=
  ∀ t : ℕ → ℕ, (∀ᶠ j in atTop, 10 * n j ≤ t j + k * (n j / P) ∧ t j ≤ 11 * n j) →
    Tendsto (fun j => f j (t j)) atTop (𝓝 0)

private theorem step_bounds {m N : ℕ} (hP : 4 ≤ P) (hm : 0 < m) (h : m * P ≤ N) :
    N / P ≤ m * (N / P / m + 1) ∧ m * (N / P / m + 1) ≤ 2 * (N / P) ∧
      2 * (2 * (N / P)) ≤ N := by
  have hmn := (Nat.le_div_iff_mul_le (by omega : 0 < P)).mpr h
  have h₁ := Nat.mul_div_le (N / P) m
  have h₂ := Nat.lt_mul_div_succ (N / P) hm
  have h₃ := (Nat.mul_le_mul_right (N / P) hP).trans (Nat.mul_div_le N P)
  rw [Nat.mul_add, Nat.mul_one] at h₂ ⊢
  omega

private theorem Window.early {k : ℕ} (h : Window f n P k) (hn : Tendsto n atTop atTop)
    (hP : 4 ≤ P) (hC : 0 < C) (hgap : ∀ᶠ j in atTop, K * (2 * (n j / P)) ≤ w j)
    (hd : GeometricDifferences f w K C) (s : ℕ → ℕ)
    (hs : ∀ᶠ j in atTop, 10 * n j ≤ s j + (k + 1) * (n j / P) ∧ s j ≤ 10 * n j) :
    Tendsto (fun j => f j (s j)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hlim : Tendsto (fun m : ℕ => C * (1 / 4 : ℝ)^m) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).const_mul C
  obtain ⟨m,hm,hsmall⟩ :=
    ((eventually_gt_atTop 0).and (hlim.eventually_lt_const hε)).exists
  let d (j : ℕ) := n j / P / m + 1
  let F (j l : ℕ) := f j (s j + l * d j)
  have hstep := hn.eventually (eventually_ge_atTop (m * P))
  have hfar (l : ℕ) (hl : m ≤ l) (hl' : l ≤ m + m) :
      Tendsto (fun j => F j l) atTop (𝓝 0) := by
    refine h (fun j => s j + l * d j) ?_
    filter_upwards [hs,hstep] with j hj hN
    have ⟨ha,hb,hc⟩ := step_bounds hP hm hN
    have hlo := ha.trans (Nat.mul_le_mul_right (d j) hl)
    have hhi := Nat.mul_le_mul_right (d j) hl'
    rw [add_mul] at hhi
    rw [Nat.succ_mul k] at hj
    change m * d j ≤ _ at hb
    omega
  have hB : 0 < C * (1 / 16 : ℝ)^m := by positivity
  have hend : ∀ᶠ j in atTop, ∀ k ≤ m,
      |(fwdDiff 1)^[k] (F j) m| ≤ C * (1 / 16) ^ m := by
    refine (eventually_all_finite (Set.finite_le_nat m)).mpr fun l hl => ?_
    filter_upwards [Metric.tendsto_nhds.mp (terminal_difference hfar l hl) _ hB] with j hj
    simpa only [Real.dist_eq,sub_zero] using hj.le
  filter_upwards [hend,hgap,hd,hstep] with j hj hg hdiff hN
  have htop (l : ℕ) (_ : l ≤ m) : |(fwdDiff 1)^[m] (F j) l| ≤ C * (1 / 16) ^ m := by
    have hbudget := (Nat.mul_le_mul_left K (step_bounds hP hm hN).2.1).trans hg
    have hshift := fwdDiff_iter_comp_add 1 (F j) l m 0
    have hfunc : (fun r => F j (r + l)) = fun r => f j (s j + l * d j + r * d j) := by
      funext r
      simp only [F,add_mul]
      congr 1
      omega
    rw [zero_add,hfunc] at hshift
    rw [← hshift]
    exact hdiff m (d j) _ hm (Nat.succ_pos _) hbudget
  have h₀ := backward hB.le htop hj
  rw [show F j 0 = f j (s j) by simp [F],pow_mul,mul_left_comm,← mul_pow,
    show (2 : ℝ)^2 * (1 / 16) = 1 / 4 by norm_num] at h₀
  rw [Real.dist_eq,sub_zero]
  exact h₀.trans_lt hsmall

private theorem Window.next {k : ℕ} (h : Window f n P k) (hn : Tendsto n atTop atTop)
    (hP : 4 ≤ P) (hC : 0 < C) (hgap : ∀ᶠ j in atTop, K * (2 * (n j / P)) ≤ w j)
    (hd : GeometricDifferences f w K C) : Window f n P (k + 1) := by
  intro t ht
  have h₁ := h.early hn hP hC hgap hd (fun j => min (t j) (10 * n j)) (by
    filter_upwards [ht] with j hj
    omega)
  have h₂ := h (fun j => max (t j) (10 * n j)) (by
    filter_upwards [ht] with j hj
    omega)
  have h₃ := h (fun j => 10 * n j) (Eventually.of_forall fun _ => by omega)
  have hh := (h₁.add h₂).sub h₃
  rw [zero_add,sub_zero] at hh
  refine hh.congr fun j => ?_
  rcases le_total (t j) (10*n j) with hj | hj
  · rw [min_eq_left hj,max_eq_right hj,add_sub_cancel_right]
  · rw [min_eq_right hj,max_eq_left hj,add_sub_cancel_left]

/-- Vanishing for every choice of terminal translation in the lattice
interval from 10n to 11n propagates to zero translation. -/
theorem GeometricDifferences.origin (hd : GeometricDifferences f w K C)
    (hn : Tendsto n atTop atTop) (hC : 0 < C)
    (hw : ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * n j ≤ (w j : ℝ))
    (he : ∀ t : ℕ → ℕ, (∀ᶠ j in atTop, 10 * n j ≤ t j ∧ t j ≤ 11 * n j) →
      Tendsto (fun j => f j (t j)) atTop (𝓝 0)) :
    Tendsto (fun j => f j 0) atTop (𝓝 0) := by
  obtain ⟨c,hc,hw⟩ := hw
  obtain ⟨P,hP⟩ := exists_nat_gt (max (4 : ℝ) (2 * K / c))
  have hp : 4 ≤ P := by exact_mod_cast (le_max_left _ _).trans hP.le
  have hK := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hP.le)
  have hg : ∀ᶠ j in atTop, K * (2 * (n j / P)) ≤ w j := by
    filter_upwards [hw] with j hj
    have h' : (P : ℝ) * (n j / P : ℕ) ≤ (n j : ℝ) := by exact_mod_cast Nat.mul_div_le (n j) P
    have h'' : (K : ℝ) * (2 * (n j / P : ℕ)) ≤ (w j : ℝ) := by
      calc
        _ = 2 * (K : ℝ) * (n j / P : ℕ) := by ring
        _ ≤ P * c * (n j / P : ℕ) := mul_le_mul_of_nonneg_right hK (by positivity)
        _ = c * (P * (n j / P : ℕ) : ℝ) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left h' hc.le).trans hj
    exact_mod_cast h''
  have h (k : ℕ) : Window f n P k := by
    induction k with
    | zero =>
      intro t ht
      exact he t (by simpa using ht)
    | succ k ih => exact ih.next hn hp hC hg hd
  refine h (20 * P) (fun _ => 0) ?_
  filter_upwards [hn.eventually (eventually_ge_atTop P)] with j hj
  have hP0 : 0 < P := by omega
  have hh : P ≤ P * (n j / P) := Nat.le_mul_of_pos_right _ (Nat.div_pos hj hP0)
  have ht := Nat.lt_mul_div_succ (n j) hP0
  rw [Nat.mul_add,Nat.mul_one] at ht
  rw [Nat.mul_assoc]
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Backward
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Transport a zero pairing over a fixed number of lattice intervals.
The width may be small compared to the distance from the origin.
The limit filter also accommodates the widths of the insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter Function
open scoped Topology
open Stress.Fixed.Shell.Slide (backward)

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {f : ι → ℕ → ℝ} {C : ℝ}

/-- Uniform differences up to twice the unit length. -/
def Bound (l : Filter ι) (n : ι → ℕ) (f : ι → ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ᶠ i in l, ∀ m d t : ℕ, 0 < m → 0 < d → m*d ≤ 2*n i →
    |(fwdDiff 1)^[m] (fun j => f i (t + j*d)) 0| ≤ C * (1 / 16) ^ m

/-- A block of four unit intervals at a prescribed offset. -/
def Far (l : Filter ι) (n : ι → ℕ) (q : ℕ) (t : ι → ℕ) : Prop :=
  ∀ᶠ i in l, q*n i ≤ t i ∧ t i ≤ q*n i + 4*n i

private theorem last {F : ι → ℕ → ℝ} {m : ℕ}
    (h : ∀ t, m ≤ t → t ≤ m+m → Tendsto (fun i => F i t) l (𝓝 0)) :
    ∀ k ≤ m, Tendsto (fun i => (fwdDiff 1)^[k] (F i) m) l (𝓝 0) := by
  suffices aux : ∀ k t, m ≤ t → t + k ≤ m + m →
      Tendsto (fun i => (fwdDiff 1)^[k] (F i) t) l (𝓝 0) from
    fun k hk => aux k m le_rfl (by omega)
  intro k
  induction k with
  | zero => exact fun t ht ht' => h t ht ht'
  | succ k ih =>
    intro t ht ht'
    simp only [iterate_succ_apply', fwdDiff]
    simpa only [sub_zero] using
      (ih (t + 1) (by omega) (by omega)).sub (ih t ht (by omega))

private theorem step {q : ℕ} (hn : Tendsto n l atTop) (hC : 0 < C) (hd : Bound l n f C)
    (h : ∀ t, Far l n (q+1) t → Tendsto (fun i => f i (t i)) l (𝓝 0))
    (s : ι → ℕ) (hs : ∀ᶠ i in l, q*n i ≤ s i ∧ s i ≤ (q+1)*n i) :
    Tendsto (fun i => f i (s i)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hlim : Tendsto (fun m : ℕ => C * (1 / 4 : ℝ)^m) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).const_mul C
  obtain ⟨m,hm,hsmall⟩ :=
    ((eventually_gt_atTop 0).and (hlim.eventually_lt_const hε)).exists
  let d (i : ι) := n i / m + 1
  let F (i : ι) (j : ℕ) := f i (s i + j*d i)
  have hbudget : ∀ᶠ i in l, n i ≤ m*d i ∧ m*d i ≤ 2*n i := by
    filter_upwards [hn.eventually (eventually_ge_atTop m)] with i hi
    exact ⟨(Nat.lt_mul_div_succ (n i) hm).le, by
      dsimp [d]
      rw [Nat.mul_add, Nat.mul_one]
      have := Nat.mul_div_le (n i) m
      omega⟩
  have hfar (j : ℕ) (hj : m ≤ j) (hj' : j ≤ m + m) :
      Tendsto (fun i => F i j) l (𝓝 0) := by
    refine h (fun i => s i + j*d i) ?_
    filter_upwards [hs,hbudget] with i hi hb
    have hlo := Nat.mul_le_mul_right (d i) hj
    have hhi := Nat.mul_le_mul_right (d i) hj'
    rw [add_mul] at hhi
    rw [Nat.succ_mul] at hi ⊢
    omega
  have hB : 0 < C * (1 / 16 : ℝ)^m := by positivity
  have hend : ∀ᶠ i in l, ∀ k ≤ m,
      |(fwdDiff 1)^[k] (F i) m| ≤ C * (1 / 16) ^ m := by
    refine (eventually_all_finite (Set.finite_le_nat m)).mpr fun k hk => ?_
    filter_upwards [Metric.tendsto_nhds.mp (last hfar k hk) _ hB] with i hi
    simpa only [Real.dist_eq,sub_zero] using hi.le
  filter_upwards [hend,hd,hbudget] with i hi hdiff hb
  have htop (j : ℕ) (_ : j ≤ m) : |(fwdDiff 1)^[m] (F i) j| ≤ C * (1 / 16) ^ m := by
    have hshift := fwdDiff_iter_comp_add 1 (F i) j m 0
    have hfunc : (fun b => F i (b + j)) = fun b => f i (s i + j*d i + b*d i) := by
      funext b
      simp only [F,add_mul]
      congr 1
      omega
    rw [zero_add,hfunc] at hshift
    rw [← hshift]
    exact hdiff m (d i) _ hm (Nat.succ_pos _) hb.2
  have h₀ := backward hB.le htop hi
  rw [show F i 0 = f i (s i) by simp [F],pow_mul,mul_left_comm,← mul_pow,
    show (2 : ℝ)^2 * (1 / 16) = 1 / 4 by norm_num] at h₀
  rw [Real.dist_eq,sub_zero]
  exact h₀.trans_lt hsmall

theorem Bound.zero (hd : Bound l n f C) (hn : Tendsto n l atTop) (hC : 0 < C)
    {q : ℕ} (h : ∀ t, Far l n q t → Tendsto (fun i => f i (t i)) l (𝓝 0)) :
    Tendsto (fun i => f i 0) l (𝓝 0) := by
  induction q with
  | zero => exact h (fun _ => 0) (.of_forall fun i => by simp)
  | succ q ih =>
    apply ih
    intro t ht
    have h₁ := step hn hC hd h (fun i => min (t i) ((q+1)*n i)) (by
      filter_upwards [ht] with i hi
      rw [Nat.succ_mul]
      omega)
    have h₂ := h (fun i => max (t i) ((q+1)*n i)) (by
      filter_upwards [ht] with i hi
      rw [Nat.succ_mul]
      omega)
    have h₃ := h (fun i => (q+1)*n i) (.of_forall fun i => ⟨le_rfl, Nat.le_add_right ..⟩)
    have hh := (h₁.add h₂).sub h₃
    rw [zero_add,sub_zero] at hh
    refine hh.congr fun i => ?_
    rcases le_total (t i) ((q+1)*n i) with hi | hi
    · rw [min_eq_left hi,max_eq_right hi,add_sub_cancel_right]
    · rw [min_eq_right hi,max_eq_left hi,add_sub_cancel_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end

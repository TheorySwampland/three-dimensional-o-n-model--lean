module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Window

/-! A partition of unity on a cubic grid. Every cell window has small support, and finitely many centres cover a fixed ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter
open Threshold State State.Arrival
open Height.Wave (Space)
open scoped Topology
variable {t τ : ℝ} {N : ℕ} {x : Space} {n : Site}

/-- The unit tent on the line. -/
def hat (t : ℝ) : ℝ := max 0 (1-|t|)

@[fun_prop] theorem continuous_hat : Continuous hat := by unfold hat; fun_prop
theorem hat_nonneg (t : ℝ) : 0 ≤ hat t := le_max_left ..
theorem hat_zero (h : 1 ≤ |t|) : hat t = 0 := max_eq_left (by linarith)

theorem hat_pair (t : ℝ) : hat (t-⌊t⌋) + hat (t-(⌊t⌋+1:ℤ)) = 1 := by
  have h₀ := Int.floor_le t
  have h₁ := (Int.lt_floor_add_one t).le
  rw [hat,hat,Int.cast_add,Int.cast_one,abs_of_nonneg (by linarith),abs_of_nonpos (by linarith),
    max_eq_right (by linarith),max_eq_right (by linarith)]
  ring

theorem hat_far {k : ℤ} (h₀ : k ≠ ⌊t⌋) (h₁ : k ≠ ⌊t⌋+1) : hat (t-k) = 0 := by
  apply hat_zero
  have hf := Int.floor_le t
  have hl := (Int.lt_floor_add_one t).le
  rcases lt_or_gt_of_ne h₀ with h | h
  · have : (k:ℝ) + 1 ≤ ⌊t⌋ := by exact_mod_cast h
    exact le_abs.mpr (.inl (by linarith))
  · have h2 : ⌊t⌋ + 2 ≤ k := by omega
    have : (⌊t⌋:ℝ) + 2 ≤ k := by exact_mod_cast h2
    exact le_abs.mpr (.inr (by linarith))

theorem sum_support {s u : Finset ℤ} {f : ℤ → ℝ} (h₀ : ∀ k, 0 ≤ f k) (h : ∀ k ∈ s, f k ≠ 0 → k ∈ u) :
    ∑ k ∈ s, f k ≤ ∑ k ∈ u, f k := by
  classical
  rw [← Finset.sum_filter_ne_zero]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun k hk => h k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2) fun k _ _ => h₀ k

theorem hat_sum_le (s : Finset ℤ) (t : ℝ) : ∑ k ∈ s, hat (t-k) ≤ 1 := by
  rw [← hat_pair t,← Finset.sum_pair (f := fun k : ℤ => hat (t-k)) (show ⌊t⌋ ≠ ⌊t⌋+1 by omega)]
  refine sum_support (fun _ => hat_nonneg _) fun k _ hk => ?_
  rw [Finset.mem_insert,Finset.mem_singleton]
  by_contra! hn
  exact hk (hat_far hn.1 hn.2)

theorem hat_sum (h : |t| ≤ N) : ∑ k ∈ Finset.Icc (-(N:ℤ)) N, hat (t-k) = 1 := by
  refine le_antisymm (hat_sum_le _ _) ?_
  rw [← hat_pair t,← Finset.sum_pair (f := fun k : ℤ => hat (t-k)) (show ⌊t⌋ ≠ ⌊t⌋+1 by omega)]
  refine sum_support (fun _ => hat_nonneg _) fun k hk h0 => ?_
  have ha := abs_le.mp h
  have h₁ := not_le.mp (mt hat_zero h0)
  have hb := abs_lt.mp h₁
  rw [Finset.mem_Icc]
  constructor
  · have : -(N:ℝ) - 1 < k := by linarith
    have : -(N:ℤ) - 1 < k := by exact_mod_cast this
    omega
  · have : (k:ℝ) < N + 1 := by linarith
    have : k < (N:ℤ) + 1 := by exact_mod_cast this
    omega

/-- The cell window of side τ. -/
def cell (τ : ℝ) (x : Space) : ℝ := ∏ i, hat (x i/τ)

/-- The grid of side τ. -/
def grid (τ : ℝ) (n : Site) : Space := τ • Height.point n

theorem cell_window (hτ : 0 < τ) : Window (cell τ) (2*τ) := by
  refine ⟨?_,fun x => Finset.prod_nonneg fun i _ => hat_nonneg _,fun x hx => ?_⟩
  · unfold cell
    fun_prop
  · have hf : τ < ‖x.ofLp‖ := by linarith [le_flat x]
    obtain ⟨i,hi⟩ : ∃ i, τ < |x i| := by
      by_contra! hn
      exact hf.not_ge ((pi_norm_le_iff_of_nonneg hτ.le).mpr fun i => hn i)
    refine Finset.prod_eq_zero (Finset.mem_univ i) (hat_zero ?_)
    rw [abs_div,abs_of_pos hτ,le_div_iff₀ hτ,one_mul]
    exact hi.le

theorem cell_grid (hτ : 0 < τ) (x : Space) (n : Site) :
    shift (grid τ n) (cell τ) x = ∏ i, hat (x i/τ - n i) := by
  change ∏ i, hat ((x - grid τ n) i/τ) = _
  refine Finset.prod_congr rfl fun i _ => congrArg hat ?_
  rw [grid,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Height.point]
  field_simp

theorem cell_sum_le (hτ : 0 < τ) (N : ℕ) (x : Space) : ∑ n ∈ box N, shift (grid τ n) (cell τ) x ≤ 1 := by
  simp only [cell_grid hτ]
  rw [box,← Finset.prod_univ_sum (fun _ => Finset.Icc (-(N:ℤ)) N) fun i k => hat (x i/τ-k)]
  exact (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun _ _ => hat_nonneg _)
    fun i _ => hat_sum_le _ _).trans_eq Finset.prod_const_one

theorem cell_sum (hτ : 0 < τ) (h : ‖x‖ ≤ N*τ) : ∑ n ∈ box N, shift (grid τ n) (cell τ) x = 1 := by
  simp only [cell_grid hτ]
  rw [box,← Finset.prod_univ_sum (fun _ => Finset.Icc (-(N:ℤ)) N) fun i k => hat (x i/τ-k)]
  refine Finset.prod_eq_one fun i _ => hat_sum ?_
  rw [abs_div,abs_of_pos hτ,div_le_iff₀ hτ]
  exact ((norm_le_pi_norm x.ofLp i).trans (flat_le x)).trans h

theorem cell_mass (hτ : 0 < τ) : 0 < ∫ x, cell τ x := by
  have hw := cell_window hτ
  refine hw.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hw.compact hw.nonneg (x := 0) ?_
  simp [cell,hat]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end

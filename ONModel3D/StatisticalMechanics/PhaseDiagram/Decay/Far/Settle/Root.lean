module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Root
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt.Rayleigh

/-! The coefficients of a real-rooted polynomial are bounded by the first two of them,
reconnect/trace.md (2). The logarithmic derivatives are the power sums of the reciprocal
roots, and those of order at least two are bounded by the sum of the squares. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Settle

open Polynomial Filter
open scoped Topology
open StatisticalMechanics.LeeYang
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang
open Truncation (StableAt applyList adjust)
open Tilt (reading)
open MvPolynomial (affineLineRestriction)

theorem coeff_le {p : ℝ[X]} (hp : p.Splits) (h0 : p.eval 0 = 1) {s : ℝ} (hs : 0 ≤ s)
    (h : 2 * p.coeff 1 ^ 2 - 2 * p.coeff 2 ≤ s ^ 2) (n : ℕ) : |p.coeff n| ≤ s ^ n := by
  obtain ⟨k, r, hr⟩ := powerSum_of_splits hp h0
  have hc : p.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero, h0]
  have e0 := powerSum_eq p.coeff 0
  have e1 := powerSum_eq p.coeff 1
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, mul_one, sub_zero] at e0
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_one] at e1
  norm_num at e1
  rw [e0] at e1
  have hsq : p.coeff 1 ^ 2 + ∑ i, r i ^ 2 ≤ s ^ 2 := by
    rw [← hr 1, e1]; linarith
  have hS : 0 ≤ ∑ i, r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hri (i : Fin k) : |r i| ≤ s := by
    refine abs_le_of_sq_le_sq (?_ : r i ^ 2 ≤ s ^ 2) hs
    have := Finset.single_le_sum (f := fun i => r i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    linarith [sq_nonneg (p.coeff 1)]
  have hP (n : ℕ) : |powerSum p.coeff n| ≤ s ^ (n + 1) := by
    cases n with
    | zero =>
      rw [e0, abs_neg, zero_add, pow_one]
      exact abs_le_of_sq_le_sq (by linarith) hs
    | succ n =>
      rw [hr]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ i, s ^ n * r i ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [abs_pow, show n + 1 + 1 = n + 2 by rfl, pow_add, sq_abs]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hri i) n) (sq_nonneg _)
        _ = s ^ n * ∑ i, r i ^ 2 := by rw [Finset.mul_sum]
        _ ≤ s ^ n * s ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [sq_nonneg (p.coeff 1)]
        _ = _ := by rw [← pow_add]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [hc]; simp
    | succ n =>
      have e := powerSum_eq p.coeff n
      have h1 : ((n:ℝ) + 1) * p.coeff (n + 1) = -(powerSum p.coeff n) -
          ∑ j ∈ Finset.range n, powerSum p.coeff j * p.coeff (n - j) := by linarith
      have h2 : |∑ j ∈ Finset.range n, powerSum p.coeff j * p.coeff (n - j)| ≤ n * s ^ (n + 1) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ _j ∈ Finset.range n, s ^ (n + 1) := Finset.sum_le_sum fun j hj => by
              have hj := Finset.mem_range.mp hj
              rw [abs_mul]
              refine (mul_le_mul (hP j) (ih (n - j) (by omega)) (abs_nonneg _) (by positivity)).trans_eq ?_
              rw [← pow_add]; congr 1; omega
          _ = _ := by simp
      have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
      have h3 : ((n:ℝ) + 1) * |p.coeff (n + 1)| ≤ ((n:ℝ) + 1) * s ^ (n + 1) := by
        rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn, h1]
        refine (abs_sub _ _).trans ?_
        rw [abs_neg]
        linarith [hP n]
      exact le_of_mul_le_mul_left h3 hn

/-- The same bound without the normalization at zero. -/
theorem coeff_le_mul {p : ℝ[X]} (hp : p.Splits) (h0 : p.coeff 0 ≠ 0) {s : ℝ} (hs : 0 ≤ s)
    (h : 2 * p.coeff 1 ^ 2 - 2 * (p.coeff 0 * p.coeff 2) ≤ s ^ 2 * p.coeff 0 ^ 2) (n : ℕ) :
    |p.coeff n| ≤ |p.coeff 0| * s ^ n := by
  have hq : (C (p.coeff 0)⁻¹ * p).Splits := (Splits.C _).mul hp
  have h1 := coeff_le hq (by rw [eval_mul, eval_C, ← coeff_zero_eq_eval_zero, inv_mul_cancel₀ h0]) hs
    (by
      rw [coeff_C_mul, coeff_C_mul]
      have h2 : 0 < p.coeff 0 ^ 2 := by positivity
      rw [← mul_le_mul_iff_left₀ h2]
      refine le_trans (le_of_eq ?_) h
      field_simp) n
  rw [coeff_C_mul, abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr h0)] at h1
  exact h1

variable {J : Type*} [Fintype J] {N : ℕ+} {i : Fin N} {v e : Axis J N → ℝ} {H : (J → Spin N) → ℝ}

theorem apply_replicate (e : Axis J N → ℝ) (P : MvPolynomial (Axis J N) ℝ) (n : ℕ) :
    applyList (List.replicate n e) P = (dir e)^[n] P := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, applyList, ih, Function.iterate_succ_apply']

private theorem reading_future [Nonempty J] (h : Admits i H) (hv : v none = 0)
    (he : e ∈ future J i) {s : ℝ} (hs : 0 ≤ s) (h0 : reading H i [] v [] ≠ 0)
    (hlt : 2 * reading H i [] v [e] ^ 2 - reading H i [] v [] * reading H i [] v [e, e] <
      s ^ 2 * reading H i [] v [] ^ 2) (n : ℕ) :
    |reading H i [] v (List.replicate n e)| ≤ n.factorial * (|reading H i [] v []| * s ^ n) := by
  obtain ⟨hH, x, P, M, r, hx, hP, hr⟩ := h
  have hL (n : ℕ) := Tilt.limit hH hv hx hr (l := []) (k := List.replicate n e) (by simp)
    fun u hu => by rw [List.eq_of_mem_replicate hu]; exact he.1
  simp only [Tilt.tilts, List.foldr_nil, apply_replicate] at hL
  set c := Real.exp r * partition H
  have hc : 0 < c := mul_pos (Real.exp_pos _) (StatisticalMechanics.LeeYang.partition_pos hH)
  clear_value c
  let q (m : ℕ) := affineLineRestriction (x + v) e (P m)
  have hq (n : ℕ) : Tendsto (fun m => (q m).coeff n) atTop
      (𝓝 (c * reading H i [] v (List.replicate n e) / n.factorial)) := by
    refine ((hL n).div_const _).congr fun m => ?_
    rw [← coeff_line, mul_div_cancel_left₀ _ (by positivity)]
  have q0 := hq 0
  have q1 := hq 1
  have q2 := hq 2
  simp only [List.replicate, Nat.factorial, Nat.cast_one, div_one] at q0 q1 q2
  norm_num at q2
  have e0 := q0.eventually_ne (mul_ne_zero hc.ne' h0)
  have e1 := ((q1.pow 2).const_mul 2 |>.sub ((q0.mul q2).const_mul 2)).eventually_lt
    ((q0.pow 2).const_mul (s ^ 2)) (by
      have h2 := mul_lt_mul_of_pos_left hlt (by positivity : 0 < c ^ 2)
      linarith)
  have h3 : ∀ᶠ m in atTop, |(q m).coeff n| ≤ |(q m).coeff 0| * s ^ n := by
    filter_upwards [e0, e1, eventually_gt_atTop 0] with m h1 h2 hm
    exact coeff_le_mul (((hP m hm).2 e he).2 (x + v)) h1 hs h2.le n
  have h4 := le_of_tendsto_of_tendsto (hq n).abs (q0.abs.mul_const (s ^ n)) h3
  rw [abs_div, abs_mul, abs_mul, abs_of_pos hc, Nat.abs_cast, div_le_iff₀ (by positivity)] at h4
  exact le_of_mul_le_mul_left (by linarith) hc

/-- The powers of a causal insertion at a real base point are bounded by the first two. -/
theorem reading_le [Nonempty J] (h : Admits i H) (hv : v none = 0)
    (he : e ∈ causal J i) {s : ℝ} (hs : 0 ≤ s) (h0 : reading H i [] v [] ≠ 0)
    (hlt : 2 * reading H i [] v [e] ^ 2 - reading H i [] v [] * reading H i [] v [e, e] <
      s ^ 2 * reading H i [] v [] ^ 2) (n : ℕ) :
    |reading H i [] v (List.replicate n e)| ≤ n.factorial * (|reading H i [] v []| * s ^ n) := by
  let u := beam (fun _ : J => 1) i
  have hu : u ∈ future J i := future_beam i (fun _ => one_pos)
  have ht (n : ℕ) := Tilt.reading_adjust h.1 i u v [] (List.replicate n e)
  simp only [List.map_nil, List.map_replicate] at ht
  have t1 := ht 1
  have t2 := ht 2
  simp only [List.replicate] at t1 t2
  have hev := ((t1.pow 2).const_mul 2 |>.sub (t2.const_mul (reading H i [] v []))).eventually
    (gt_mem_nhds hlt)
  refine le_of_tendsto (ht n).abs ?_
  filter_upwards [self_mem_nhdsWithin, hev] with t ht h1
  exact reading_future h hv (causal_add_future he (future_smul hu ht)) hs h0 h1 n

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Settle
end

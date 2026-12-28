module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Analytic.ConvergenceRadius
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Vectors with analytic inner products on short grids

This is the real form of the argument of
StressTensor.IsingIII.OPE.Buffered.Magnetic.Span. A polynomial
approximation of the inner products bounds the differences of the
vectors. A grid whose first half lies in a subspace then has its
endpoint exponentially close to this subspace.
-/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Grid

open scoped InnerProductSpace

section Series

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem line_term (P : FormalMultilinearSeries ℝ E ℝ) (k : ℕ) (x h : E) (t : ℝ) :
    P k (fun _ => x + t • h) =
      ∑ s : Finset (Fin k), t ^ s.card • P k (s.piecewise (fun _ => h) (fun _ => x)) := by
  rw [add_comm x]
  change P k ((fun _ => t • h) + fun _ => x) = _
  rw [(P k).map_add_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  let v := s.piecewise (fun _ => h) (fun _ => x)
  have he : s.piecewise (fun i => t • v i) v = s.piecewise (fun _ => t • h) (fun _ => x) := by
    funext i
    by_cases hi : i ∈ s <;> simp [v, Finset.piecewise, hi]
  simpa only [he, Finset.prod_const] using (P k).map_piecewise_smul (fun _ => t) v s

/-- The term of arity k has degree at most k on every affine line,
so an n-fold difference kills the entire partial sum through k < n. -/
theorem partialSum_diff_zero (P : FormalMultilinearSeries ℝ E ℝ) (n : ℕ) (x h : E) :
    (fwdDiff h)^[n] (P.partialSum n) x = 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  simp only [FormalMultilinearSeries.partialSum, ← Nat.cast_smul_eq_nsmul ℝ,
    line_term, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ => ?_
  have hs : s.card < n :=
    (s.card_le_univ.trans_eq (Fintype.card_fin k)).trans_lt (Finset.mem_range.mp hk)
  have hz := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) hs) (0 : ℝ)
  rw [fwdDiff_iter_eq_sum_shift] at hz
  simp only [zero_add, nsmul_eq_mul, mul_one, Pi.zero_apply] at hz
  simp only [← smul_assoc, ← Finset.sum_smul, hz, zero_smul]

/-- A single closed ball gives the same geometric decay rate for
every truncation order, including zero. -/
theorem analytic_tail
    {K : E → ℝ} {p : E} (hk : AnalyticAt ℝ K p) :
    ∃ C > (0 : ℝ), ∃ r > (0 : ℝ), ∃ P : FormalMultilinearSeries ℝ E ℝ,
      ∀ (n : ℕ) (z : E), ‖z‖ ≤ r → ‖K (p + z) - P.partialSum n z‖ ≤ C * (1 / 256 : ℝ) ^ n := by
  obtain ⟨P,R,hP⟩ := hk
  obtain ⟨s,hs,hsR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hP.r_pos
  have hs' : 0 < (s : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hs)
  obtain ⟨a,ha,C,hC,hbound⟩ := hP.uniform_geometric_approx' hsR
  have hq : (0 : ℝ) < 1 / 256 := by norm_num
  refine ⟨C,hC,_,mul_pos hq hs',P,?_⟩
  intro n z hz
  have hin : z ∈ Metric.ball (0 : E) s := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hz.trans_lt (mul_lt_of_lt_one_left hs' (by norm_num))
  have hn := div_nonneg (norm_nonneg z) hs'.le
  have hle : a * (‖z‖ / s) ≤ 1 / 256 :=
    (mul_le_of_le_one_left hn ha.2.le).trans ((div_le_iff₀ hs').mpr hz)
  exact (hbound z hin n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ha.1.le hn) hle n) hC.le)

end Series

section Difference

variable {X H : Type*} [NormedAddCommGroup X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem diff_norm {Y : Type*} [NormedAddCommGroup Y]
    (f : X → Y) (h x : X) (n : ℕ) (B : ℝ)
    (hf : ∀ k : ℕ, k ≤ n → ‖f (x + k • h)‖ ≤ B) :
    ‖(fwdDiff h)^[n] f x‖ ≤ 2 ^ n * B := by
  induction n generalizing x with
  | zero => simpa using hf 0 le_rfl
  | succ n ih =>
    have hl := ih x fun k hk => hf k (Nat.le_succ_of_le hk)
    have hr := ih (x + h) fun k hk => by
      rw [add_right_comm, add_assoc, ← succ_nsmul]
      exact hf (k+1) (Nat.succ_le_succ hk)
    rw [Function.iterate_succ_apply']
    exact (norm_sub_le _ _).trans ((add_le_add hr hl).trans_eq (by ring))

private theorem diff_inner (v : X → H) (x y h : X) (m n : ℕ) :
    ⟪(fwdDiff h)^[m] v x, (fwdDiff h)^[n] v y⟫_ℝ =
      (fwdDiff (h, (0 : X)))^[m]
        ((fwdDiff ((0 : X), h))^[n] (fun z : X × X => ⟪v z.1,v z.2⟫_ℝ)) (x,y) := by
  induction m generalizing x with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    induction n generalizing y with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [fwdDiff, inner_sub_right, Prod.mk_add_mk, add_zero]
      exact congrArg₂ (· - ·) (ih (y+h)) (ih y)
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [fwdDiff, inner_sub_left, Prod.mk_add_mk, add_zero]
    exact congrArg₂ (· - ·) (ih (x+h)) (ih x)

/-- The n-th forward difference is exponentially small if the Gram
kernel on the grid admits a suitably accurate polynomial approximation. -/
theorem diff_bound (v : X → H) (x h : X) (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (P : X × X → ℝ) (hP : ∀ z, (fwdDiff ((0 : X),h))^[n] P z = 0)
    (hb : ∀ i : ℕ, i ≤ n → ∀ j : ℕ, j ≤ n →
      ‖⟪v (x + i • h), v (x + j • h)⟫_ℝ - P (x + i • h, x + j • h)‖ ≤
        C * (1 / 256 : ℝ) ^ n) :
    ‖(fwdDiff h)^[n] v x‖ ≤ Real.sqrt C * (1 / 8 : ℝ) ^ n := by
  let K := fun z : X × X => ⟪v z.1, v z.2⟫_ℝ
  have he : (fwdDiff ((0 : X),h))^[n] K = (fwdDiff ((0 : X),h))^[n] (K - P) := by
    have hz : (fwdDiff ((0 : X),h))^[n] P = 0 := funext hP
    have h₁ := fwdDiff_iter_add ((0 : X),h) (K-P) P n
    rwa [sub_add_cancel, hz, add_zero] at h₁
  have hsq (u : H) : ‖u‖ ^ 2 = ‖⟪u,u⟫_ℝ‖ := by
    rw [real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _)]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hsq, diff_inner, show (fun z : X × X => ⟪v z.1, v z.2⟫_ℝ) = K from rfl, he]
  have hs : (Real.sqrt C * (1 / 8 : ℝ) ^ n) ^ 2 =
      2 ^ n * (2 ^ n * (C * (1 / 256 : ℝ) ^ n)) := by
    rw [mul_pow, Real.sq_sqrt hC, ← pow_mul, mul_comm n 2, pow_mul,
      show (1 / 8 : ℝ) ^ 2 = 2 * (2 * (1 / 256)) by norm_num, mul_pow, mul_pow]
    ring
  rw [hs]
  refine diff_norm _ _ _ _ _ fun i hi => diff_norm _ _ _ _ _ fun j hj => ?_
  simp only [Pi.sub_apply, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, K]
  exact hb i hi j hj

private theorem diff_mem (v : X → H) (M : Submodule ℝ H) (x h : X) (i : ℕ)
    (hM : ∀ j : ℕ, j ≤ i → v (x + j • h) ∈ M) :
    (fwdDiff h)^[i] v x ∈ M := by
  induction i generalizing x with
  | zero => simpa using hM 0 le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    refine M.sub_mem (ih (x+h) ?_) (ih x (fun j hj => hM j (Nat.le_succ_of_le hj)))
    intro j hj
    rw [add_right_comm, add_assoc, ← succ_nsmul]
    exact hM (j+1) (Nat.succ_le_succ hj)

/-- An approximation in M can be propagated by one grid step at the
cost of adding the errors at two successive orders of difference. -/
theorem extrapolate (v : X → H) (M : Submodule ℝ H) (x h : X) (n : ℕ)
    {b : ℝ} (hb : 0 ≤ b)
    (hM : ∀ j : ℕ, j ≤ n → v (x + j • h) ∈ M)
    (hd : ∀ j : ℕ, j ≤ n → ‖(fwdDiff h)^[n] v (x + j • h)‖ ≤ b) :
    ∃ w ∈ M, ‖v (x + (2 * n) • h) - w‖ ≤ 2 ^ (2 * n) * b := by
  have aux (j i : ℕ) (hi : i ≤ n) (hij : i + j ≤ 2 * n) :
      ∃ w ∈ M, ‖(fwdDiff h)^[i] v (x + j • h) - w‖ ≤ 2 ^ j * b := by
    induction j generalizing i with
    | zero =>
      refine ⟨_, diff_mem v M x h i (fun k hk => hM k (hk.trans hi)), ?_⟩
      simpa using hb
    | succ j ih =>
      rcases hi.eq_or_lt with he | hl
      · subst i
        refine ⟨0,M.zero_mem,?_⟩
        rw [sub_zero]
        exact (hd _ (by omega)).trans
          (le_mul_of_one_le_left hb (one_le_pow₀ (by norm_num)))
      obtain ⟨u,hu,h₁⟩ := ih (i+1) hl (by omega)
      obtain ⟨w,hw,h₂⟩ := ih i hi (by omega)
      refine ⟨u+w,M.add_mem hu hw,?_⟩
      have he : (fwdDiff h)^[i] v (x + j.succ • h) =
          (fwdDiff h)^[i+1] v (x + j • h) + (fwdDiff h)^[i] v (x + j • h) := by
        rw [succ_nsmul, ← add_assoc, Function.iterate_succ_apply', fwdDiff, sub_add_cancel]
      rw [he, add_sub_add_comm]
      exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  exact aux (2 * n) 0 (Nat.zero_le _) (by omega)

end Difference

section Space

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- All grid points stay in the closed ball, and the first half lies
strictly within δ of the initial point. -/
theorem exists_grid
    {x y : X} {r δ : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (hd : dist y x < 2 * δ)
    (n : ℕ) (hn : 0 < n) :
    ∃ h : X, x + (2 * n) • h = y ∧
      (∀ k : ℕ, k ≤ 2 * n → ‖x + k • h‖ ≤ r) ∧
      ∀ k : ℕ, k ≤ n → dist (x + k • h) x < δ := by
  let m : ℝ := ((2 * n : ℕ) : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr (Nat.mul_pos (by decide) hn)
  let h : X := m⁻¹ • (y - x)
  have step (k : ℕ) : k • h = ((k : ℝ) / m) • (y - x) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, div_eq_mul_inv, mul_smul]
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [step, div_self hm.ne', one_smul, add_sub_cancel]
  · intro k hk
    rw [step, ← mem_closedBall_zero_iff]
    exact (convex_closedBall (0 : X) r).add_smul_sub_mem
      (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr hy)
      ⟨div_nonneg (Nat.cast_nonneg k) hm.le, (div_le_one hm).mpr (Nat.cast_le.mpr hk)⟩
  intro k hk
  have hf : (k : ℝ) / m ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hm zero_lt_two, one_mul, mul_comm]
    unfold m
    exact_mod_cast Nat.mul_le_mul_left 2 hk
  rw [step, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg k) hm.le)]
  rw [dist_eq_norm] at hd
  exact (mul_le_mul_of_nonneg_right hf (norm_nonneg _)).trans_lt (by linarith only [hd])

/-- A grid whose first half takes values in M has its endpoint within
C 2⁻ⁿ of M. The same ball and constant work for all orders and steps. -/
theorem analytic_grid (v : X → H) {p : X}
    (hk : AnalyticAt ℝ (fun z : X × X => ⟪v z.1,v z.2⟫_ℝ) (p,p)) :
    ∃ C > (0 : ℝ), ∃ r > (0 : ℝ), ∀ (M : Submodule ℝ H) (x h : X) (n : ℕ),
      (∀ k : ℕ, k ≤ 2*n → ‖x + k • h‖ ≤ r) →
      (∀ k : ℕ, k ≤ n → v (p + (x + k • h)) ∈ M) →
      ∃ w ∈ M, ‖v (p + (x + (2*n) • h)) - w‖ ≤ C * (1/2 : ℝ) ^ n := by
  obtain ⟨C,hC,r,hr,P,hP⟩ := analytic_tail hk
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, r, hr, ?_⟩
  intro M x h n hx hM
  let u := fun a => v (p + a)
  have hd (j : ℕ) (hj : j ≤ n) :
      ‖(fwdDiff h)^[n] u (x + j • h)‖ ≤ Real.sqrt C * (1/8 : ℝ) ^ n := by
    refine diff_bound u _ h n hC.le (P.partialSum n)
      (fun z => partialSum_diff_zero P n z _) ?_
    intro i hi k hk
    have hs (l : ℕ) (hl : l ≤ n) : ‖x + j • h + l • h‖ ≤ r := by
      rw [add_assoc, ← add_nsmul]
      exact hx (j+l) (by omega)
    apply hP n (x + j • h + i • h, x + j • h + k • h)
    exact max_le (hs i hi) (hs k hk)
  obtain ⟨w,hw,hb⟩ := extrapolate u M x h n (by positivity) hM hd
  refine ⟨w,hw,hb.trans_eq ?_⟩
  rw [pow_mul, mul_left_comm, ← mul_pow]
  norm_num

end Space

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Grid

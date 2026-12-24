module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Walk
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The sums over short walks converge to the solution on the unit box. An
exponential weight in the radii makes every step a contraction,
uniform-phase-diagram/arm/diagonal.md, lines 36–70. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal

open Function MeasureTheory Filter
open scoped Topology

/-- One integration of an exponential bound gains a factor two. -/
theorem abs_integral_le_half {f : ℝ → ℝ} {b K T ρ : ℝ} (hρ : 0 ≤ ρ)
    (hf : ∀ s, 0 ≤ s → s ≤ ρ → |f s| ≤ 2 * b * (K * Real.exp (4 * b * (T + s)))) (hK : 0 ≤ K) :
    |∫ s in (0 : ℝ)..ρ, f s| ≤ K / 2 * Real.exp (4 * b * (T + ρ)) := by
  have hd (s : ℝ) : HasDerivAt (fun t => K / 2 * Real.exp (4 * b * (T + t)))
      (2 * b * (K * Real.exp (4 * b * (T + s)))) s := by
    have h1 : HasDerivAt (fun t => 4 * b * (T + t)) (4 * b) s := by
      simpa using ((hasDerivAt_id' s).const_add T).const_mul (4 * b)
    refine (h1.exp.const_mul (K / 2)).congr_deriv ?_
    ring
  have hc : Continuous fun s => 2 * b * (K * Real.exp (4 * b * (T + s))) := by fun_prop
  have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := f)
    (g := fun s => 2 * b * (K * Real.exp (4 * b * (T + s)))) hρ
    (Eventually.of_forall fun s hs => hf s hs.1.le hs.2) (hc.intervalIntegrable 0 ρ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable 0 ρ)] at h1
  refine h1.trans (sub_le_self _ ?_)
  positivity

variable {V : Type} [Fintype V] [DecidableEq V] {B : V → V → ℝ} {g : V}
  {u : V → (V → ℤ) → (V → ℝ) → ℝ} {F₀ : (V → ℤ) → (V → ℝ) → ℝ}

theorem sum_update' (R : V → ℝ) (x : V) (s : ℝ) :
    ∑ y, update R x s y = (∑ y, R y - R x) + s := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ x), Finset.sum_sdiff_eq_sub (Finset.subset_univ _),
    Finset.sum_singleton, add_comm]

theorem Solution.integral_start (h : Solution B g u F₀) (r : V → ℤ) (R : V → ℝ) :
    u g r R = F₀ r R + ∫ s in (0 : ℝ)..R g, ∑ y, B g y *
      (u y r (update R g s) + u y (r + hop g y) (update R g s)) := by
  have hc : Continuous fun s : ℝ => ∑ y, B g y *
      (u y r (update R g s) + u y (r + hop g y) (update R g s)) := by
    have hl : Continuous fun s : ℝ => update R g s := continuous_const.update g continuous_id
    exact continuous_finsetSum _ fun y _ => continuous_const.mul
      (((h.continuous y _).comp hl).add ((h.continuous y _).comp hl))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h.start r R s)
    (hc.intervalIntegrable _ _), update_eq_self, h.base]
  ring

theorem Solution.integral_step (h : Solution B g u F₀) {x : V} (hx : x ≠ g) (r : V → ℤ)
    (R : V → ℝ) : u x r R = ∫ s in (0 : ℝ)..R x, s * ∑ y, B x y *
      (lifted g u y r (update R x s) + lifted g u y (r + hop x y) (update R x s)) := by
  have hc : Continuous fun s : ℝ => s * ∑ y, B x y *
      (lifted g u y r (update R x s) + lifted g u y (r + hop x y) (update R x s)) := by
    have hl : Continuous fun s : ℝ => update R x s := continuous_const.update x continuous_id
    exact continuous_id.mul (continuous_finsetSum _ fun y _ => continuous_const.mul
      (((continuous_lifted h.continuous y _).comp hl).add
        ((continuous_lifted h.continuous y _).comp hl)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h.step x hx r R s)
    (hc.intervalIntegrable _ _), update_eq_self, h.zero x hx, sub_zero]

/-- The error after the walks shorter than `N`. -/
theorem Solution.error (hB : Coupling B) (h : Solution B g u F₀) {F : Field V}
    (hF : ∀ r R, F r R = F₀ r R) {b : ℝ} (hb : ∀ x, ∑ y, B x y ≤ b) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ x r, ∀ R ∈ box V, |u x r R| ≤ C) (N : ℕ) :
    ∀ x r, ∀ R ∈ box V, |u x r R - approx B g F N x r R| ≤
      C * (1 / 2) ^ N * Real.exp (4 * b * ∑ y, R y) := by
  induction N with
  | zero =>
    intro x r R hR
    have h0 : approx B g F 0 x r R = 0 := by simp [approx, partialSum]
    rw [h0, sub_zero, pow_zero, mul_one]
    refine (hC x r R hR).trans (le_mul_of_one_le_right hC0 (Real.one_le_exp ?_))
    have hb0 : 0 ≤ b := (Finset.sum_nonneg fun y _ => hB.nonneg x y).trans (hb x)
    exact mul_nonneg (by linarith only [hb0]) (Finset.sum_nonneg fun y _ => (hR y).1)
  | succ N ih =>
    let K := C * (1 / 2) ^ N
    have hK : 0 ≤ K := by positivity
    have hl (y : V) (r : V → ℤ) (Q : V → ℝ) (hQ : Q ∈ box V) :
        |lifted g u y r Q - lifted g (approx B g F N) y r Q| ≤ K * Real.exp (4 * b * ∑ y, Q y) := by
      unfold lifted
      split_ifs
      · rw [← mul_sub, abs_mul, abs_of_nonneg (hQ g).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hQ g).2).trans (ih g r Q hQ)
      · exact ih y r Q hQ
    have hs (x : V) (e : V → (V → ℤ) → ℝ) (Q : V → ℝ)
        (he : ∀ y r, |e y r| ≤ K * Real.exp (4 * b * ∑ y, Q y)) (r : V → ℤ) :
        |∑ y, B x y * (e y r + e y (r + hop x y))| ≤ 2 * b * (K * Real.exp (4 * b * ∑ y, Q y)) := by
      let W := K * Real.exp (4 * b * ∑ y, Q y)
      have hW : 0 ≤ W := by positivity
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ y, B x y * (2 * W) := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [abs_mul, abs_of_nonneg (hB.nonneg x y)]
            refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (hB.nonneg x y)
            linarith only [he y r, he y (r + hop x y)]
        _ = (∑ y, B x y) * (2 * W) := (Finset.sum_mul _ _ _).symm
        _ ≤ b * (2 * W) := mul_le_mul_of_nonneg_right (hb x) (by linarith only [hW])
        _ = 2 * b * W := by ring
    intro x r R hR
    have hQ (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ R x) : update R x s ∈ box V :=
      update_box hR x ⟨h0, h1.trans (hR x).2⟩
    have hf : C * (1 / 2) ^ (N + 1) * Real.exp (4 * b * ∑ y, R y) =
        K / 2 * Real.exp (4 * b * ((∑ y, R y - R x) + R x)) := by
      rw [sub_add_cancel, pow_succ]
      ring
    have hu : Continuous fun s : ℝ => update R x s := continuous_const.update x continuous_id
    rw [hf]
    by_cases hx : x = g
    · subst hx
      rw [h.integral_start, approx_start hB, hF, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub]
      · refine abs_integral_le_half (hR x).1 (fun s h0 h1 => ?_) hK
        have h2 := hs x (fun y r => u y r (update R x s) - approx B x F N y r (update R x s))
          (update R x s) (fun y r => ih y r _ (hQ s h0 h1)) r
        rw [sum_update'] at h2
        refine (le_of_eq (congrArg _ ?_)).trans h2
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
      · exact (continuous_finsetSum _ fun y _ => continuous_const.mul
          (((h.continuous y _).comp hu).add ((h.continuous y _).comp hu))).intervalIntegrable _ _
      · exact (continuous_finsetSum _ fun y _ => continuous_const.mul
          (((continuous_approx F N y _).comp hu).add
            ((continuous_approx F N y _).comp hu))).intervalIntegrable _ _
    · rw [h.integral_step hx, approx_step F N hx, ← intervalIntegral.integral_sub]
      · refine abs_integral_le_half (hR x).1 (fun s h0 h1 => ?_) hK
        have h2 := hs x (fun y r => lifted g u y r (update R x s) -
          lifted g (approx B g F N) y r (update R x s)) (update R x s)
            (fun y r => hl y r _ (hQ s h0 h1)) r
        rw [sum_update'] at h2
        rw [← mul_sub, abs_mul, abs_of_nonneg h0]
        refine (mul_le_of_le_one_left (abs_nonneg _) (h1.trans (hR x).2)).trans
          ((le_of_eq (congrArg _ ?_)).trans h2)
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
      · exact (continuous_id.mul (continuous_finsetSum _ fun y _ => continuous_const.mul
          (((continuous_lifted h.continuous y _).comp hu).add
            ((continuous_lifted h.continuous y _).comp hu)))).intervalIntegrable _ _
      · exact (continuous_id.mul (continuous_finsetSum _ fun y _ => continuous_const.mul
          (((continuous_lifted (continuous_approx F N) y _).comp hu).add
            ((continuous_lifted (continuous_approx F N) y _).comp hu)))).intervalIntegrable _ _

/-- The expansion in closed walks. -/
theorem Solution.tendsto (hB : Coupling B) (h : Solution B g u F₀) {F : Field V}
    (hF : ∀ r R, F r R = F₀ r R) (r : V → ℤ) {R : V → ℝ} (hR : R ∈ box V) :
    Tendsto (fun N => partialSum B g F N g r R) atTop (𝓝 (u g r R)) := by
  obtain ⟨C, hC⟩ := h.bound
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC g r R hR)
  have hb (x : V) : ∑ y, B x y ≤ ∑ x, ∑ y, B x y :=
    Finset.single_le_sum (f := fun x => ∑ y, B x y)
      (fun x _ => Finset.sum_nonneg fun y _ => hB.nonneg x y) (Finset.mem_univ x)
  let W := C * Real.exp (4 * (∑ x, ∑ y, B x y) * ∑ y, R y)
  have h1 (N : ℕ) : ‖partialSum B g F N g r R - u g r R‖ ≤ W * (1 / 2) ^ N := by
    have h2 := h.error hB hF hb hC0 hC N g r R hR
    rw [approx, ite_eq_left rfl, abs_sub_comm] at h2
    refine h2.trans_eq ?_
    ring
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) h1 ?_)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).const_mul W

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal
end

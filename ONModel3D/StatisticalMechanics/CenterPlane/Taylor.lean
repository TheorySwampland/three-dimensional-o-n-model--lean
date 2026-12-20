module

public import ONModel3D.StatisticalMechanics.CenterPlane.Probe
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith

/-! The first surviving moment in center-plane/short.md, lines 34–42.
Divide the exponential series by the appropriate power along an inward ray. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open Filter
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {x : Spin N} {u : SpinSpace N} {k : ℕ}
    {L : C(Spin N,ℝ) →L[ℝ] ℝ}

private theorem scaled_series {a : ℕ → ℝ} {f : ℝ → ℝ}
    (hs : ∀ t : ℝ, HasSum (fun n => t ^ n • a n) (f t))
    (hz : ∀ j < k, a j = 0) :
    Tendsto (fun t : ℝ => f t / t^k) (𝓝[>] 0) (𝓝 (a k)) := by
  let b (n : ℕ) := a (n + k)
  have hb : Summable b := by
    obtain ⟨_, _, h⟩ := (hs 1).exists_hasSum_smul_of_apply_eq_zero hz
    simpa only [one_pow, one_smul] using h.summable
  have hl : Tendsto (fun t : ℝ => ∑' n, t ^ n • b n) (𝓝[>] 0)
      (𝓝 (∑' n, (0 : ℝ)^n • b n)) := by
    refine tendsto_tsum_of_dominated_convergence (f := fun t : ℝ => fun n => t^n • b n)
      (g := fun n => (0 : ℝ)^n • b n) hb.norm ?_ ?_
    · intro n
      exact (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.pow n)).smul tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
        with t (ht : 0 < t) (ht' : t < 1) n
      rw [norm_smul, norm_pow, Real.norm_of_nonneg ht.le]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.le ht'.le)
  rw [(HasSum.hasSum_at_zero (𝕜 := ℝ) b).tsum_eq, show b 0 = a k by simp [b]] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  obtain ⟨v, hv, h⟩ := (hs t).exists_hasSum_smul_of_apply_eq_zero hz
  exact h.tsum_eq.trans ((eq_div_iff (pow_ne_zero k ht.ne')).mpr ((mul_comm _ _).trans hv))

theorem tendsto_scaled_gap (β : ℝ) (x : Spin N) (hl : ∀ j < k, moment L j u = 0) :
    Tendsto (fun t : ℝ => gap L β x (x.val + t • u) / t^k) (𝓝[>] 0)
      (𝓝 (((k.factorial : ℝ)⁻¹ * β^k) * moment L k u)) := by
  refine scaled_series (a := fun n => ((n.factorial : ℝ)⁻¹ * β^n) * moment L n u)
    (f := fun t => gap L β x (x.val + t • u)) ?_ (fun j hj => by rw [hl j hj, mul_zero])
  intro t
  rw [gap, kernel_offset, kernel_self, one_mul]
  have hs := L.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • (β • probe u)))
  simpa only [moment, smul_pow, map_smul, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hs

private theorem eventually_inward (hu : ⟪x.val,u⟫_ℝ < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ‖x.val + t • u‖ ≤ 1 := by
  have hc : Continuous (fun t : ℝ => 2 * ⟪x.val,u⟫_ℝ + t * ‖u‖^2) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hn : 2 * ⟪x.val,u⟫_ℝ + 0 * ‖u‖^2 < 0 := by linarith only [hu]
  filter_upwards [self_mem_nhdsWithin, (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
    |>.eventually_lt_const hn] with t (ht : 0 < t) h
  have hsq : ‖x.val + t • u‖^2 ≤ 1 := by
    rw [norm_add_sq_real, norm_eq_of_mem_sphere x, real_inner_smul_right,
      norm_smul, Real.norm_of_nonneg ht.le]
    linarith only [mul_nonpos_of_nonneg_of_nonpos ht.le h.le]
  nlinarith only [hsq]

theorem moment_nonneg_of_inward (hβ : 0 < β) (hl : ∀ j < k, moment L j u = 0)
    (hg : ∀ w, ‖w‖ ≤ 1 → 0 ≤ gap L β x w) (hu : ⟪x.val,u⟫_ℝ < 0) :
    0 ≤ moment L k u := by
  have hp : 0 < (k.factorial : ℝ)⁻¹ * β^k :=
    mul_pos (inv_pos.mpr (by exact_mod_cast Nat.factorial_pos k)) (pow_pos hβ k)
  refine nonneg_of_mul_nonneg_right (ge_of_tendsto (tendsto_scaled_gap β x hl) ?_) hp
  filter_upwards [self_mem_nhdsWithin, eventually_inward hu] with t (ht : 0 < t) h
  exact div_nonneg (hg _ h) (pow_nonneg ht.le k)

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

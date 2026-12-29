module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Reciprocal
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Even test windows expanding in geometric units. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

open MeasureTheory Set Filter
open scoped ContDiff Topology

variable {b : ℝ}

private noncomputable def mask : ContDiffBump (0:ℝ) := ⟨1,2,zero_lt_one,one_lt_two⟩

private noncomputable def flat (x : ℝ) := mask x - 1

private theorem smooth_flat : ContDiff ℝ ∞ flat := mask.contDiff.sub contDiff_const

private theorem bound_flat (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedDeriv k flat x‖ * ‖x‖^k ≤ C := by
  rcases Nat.eq_zero_or_pos k with hk|hk
  · subst k
    refine ⟨1,zero_le_one,fun x => ?_⟩
    simp only [iteratedDeriv_zero,pow_zero,mul_one,Real.norm_eq_abs,flat]
    rw [abs_of_nonpos (sub_nonpos.mpr mask.le_one), neg_sub]
    exact sub_le_self _ mask.nonneg
  let g (x : ℝ) := iteratedDeriv k flat x * x^k
  have hg : Continuous g := (Tail.smooth_iterate smooth_flat k).continuous.mul
    (continuous_id.pow k)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℝ) mask.rOut).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨max C 0,le_max_right ..,fun x => ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0:ℝ) mask.rOut
  · simpa only [g,norm_mul,norm_pow] using (hC x hx).trans (le_max_left C 0)
  rw [Metric.mem_closedBall,not_le] at hx
  have he : flat =ᶠ[𝓝 x] fun _ => (-1:ℝ) := by
    filter_upwards [continuous_id.dist continuous_const |>.continuousAt.eventually
      (lt_mem_nhds hx)] with y hy
    rw [flat,mask.zero_of_le_dist (show mask.rOut ≤ dist y 0 from le_of_lt hy),zero_sub]
  rw [he.iteratedDeriv_eq k,iteratedDeriv_const]
  simpa only [hk.ne',↓reduceIte,norm_zero,zero_mul] using (le_max_right C 0)

private theorem weight_flat (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a x : ℝ),
      ‖iteratedDeriv k (fun t => flat (a*t)) x‖ * ‖x‖^k ≤ C := by
  obtain ⟨C,hc,h⟩ := bound_flat k
  refine ⟨C,hc,fun a x => ?_⟩
  rw [iteratedDeriv_comp_const_mul (smooth_flat.of_le (by simp)),norm_mul,norm_pow]
  exact le_trans (le_of_eq (by rw [norm_mul,mul_pow]; ring)) (h (a*x))

private theorem product_decay (hb : 0 < b) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a x : ℝ), 1 ≤ ‖x‖ →
      ‖iteratedDeriv k (fun t => flat (a*t) * kernel b t) x‖ * ‖x‖^(k+2) ≤ C := by
  choose C hc hC using weight_flat
  choose B hb' hB using kernel_decay hb
  let M (i : ℕ) := (k.choose i:ℝ) * C i * B (k-i)
  refine ⟨∑ i ∈ Finset.range (k+1), M i,
    Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc i)) (hb' _)),
    fun a x hx => ?_⟩
  have hu : ContDiff ℝ k (fun t => flat (a*t)) :=
    (smooth_flat.comp (contDiff_const.mul contDiff_id)).of_le (by simp)
  have hv : ContDiff ℝ k (kernel b) := (smooth_kernel hb).of_le (by simp)
  rw [iteratedDeriv_fun_mul hu.contDiffAt hv.contDiffAt]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity : 0 ≤ ‖x‖^(k+2))).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),
    show k+2 = i+(k-i+2) by omega,pow_add]
  refine le_trans ?_ (mul_le_mul
    (mul_le_mul_of_nonneg_left (hC i a x) (Nat.cast_nonneg (k.choose i))) (hB (k-i) x hx)
      (by positivity) (mul_nonneg (Nat.cast_nonneg _) (hc i)))
  exact le_of_eq (by ring)

private noncomputable def cut (n : ℕ) (x : ℝ) := mask (((n:ℝ)+1)⁻¹*x)

private theorem cut_eq (n : ℕ) {x : ℝ} (hx : ‖x‖ < n+1) : cut n x = 1 := by
  apply mask.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,norm_mul,norm_inv,
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ n+1)]
  exact inv_mul_le_iff₀ (by positivity : 0 < (n:ℝ)+1) |>.mpr (by
    change ‖x‖ ≤ ((n:ℝ)+1)*1
    rw [mul_one]
    exact hx.le)

noncomputable def win (b : ℝ) (n : ℕ) (x : ℝ) := cut n x * kernel b x

theorem tests (hb : 0 < b) (n : ℕ) :
    (∀ x, win b n (-x) = win b n x) ∧ ContDiff ℝ ∞ (win b n) ∧ HasCompactSupport (win b n) := by
  have hd : ContDiff ℝ ∞ (cut n) :=
    mask.contDiff.comp (contDiff_const.mul contDiff_id)
  have hc : HasCompactSupport (cut n) :=
    mask.hasCompactSupport.comp_smul (c := ((n:ℝ)+1)⁻¹) (by positivity)
  refine ⟨fun x => ?_, hd.mul (smooth_kernel hb), hc.mul_right⟩
  rw [win,win,cut,cut,mul_neg,ContDiffBump.neg,kernel,kernel,neg_sq]

theorem residue (hb : 0 < b) : Tail (fun n => win b n - kernel b) := by
  have he (n : ℕ) : win b n - kernel b = fun x => flat (((n:ℝ)+1)⁻¹*x) * kernel b x := by
    ext x
    simp [win,cut,flat,sub_mul]
  have hz (n : ℕ) (x : ℝ) (hx : ‖x‖ < n+1) : (win b n - kernel b) x = 0 := by
    simp [win,cut_eq n hx]
  refine ⟨fun n => (tests hb n).2.1.sub (smooth_kernel hb),hz,fun k => ?_⟩
  obtain ⟨C,hc,hh⟩ := product_decay hb k
  refine ⟨C,hc,fun n x => ?_⟩
  by_cases hx : ‖x‖ < n+1
  · have hv : win b n - kernel b =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
      exact hz n y hy
    rw [hv.iteratedDeriv_eq k,iteratedDeriv_const,ite_self,norm_zero,zero_mul]
    exact hc
  rw [he n]
  exact hh _ x (le_trans (by simp) (not_lt.mp hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

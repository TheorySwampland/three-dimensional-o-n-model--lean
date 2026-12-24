module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Doubling
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

/-! The doubling inequality bounds a function from below by its second
derivative at zero. Repeated halving is used,
continuity/density-energy.md, lines 122–140. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane

open Filter
open scoped Topology

/-- A function with value one and derivative zero at the origin. -/
theorem tendsto_log_quadratic {f f' : ℝ → ℝ} {c : ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : HasDerivAt f' c 0) (h0 : f 0 = 1) (h1 : f' 0 = 0) :
    Tendsto (fun t => Real.log (f t) / t^2) (𝓝[≠] 0) (𝓝 (c/2)) := by
  have hcont : ContinuousAt f 0 := (hf 0).continuousAt
  have hpos : ∀ᶠ t in 𝓝 (0:ℝ), 0 < f t := hcont.eventually (by
    rw [h0]
    exact lt_mem_nhds one_pos)
  have hd : Tendsto (fun t => f' t / f t / (2*t)) (𝓝[≠] 0) (𝓝 (c/2)) := by
    have hs := hf'.tendsto_slope_zero
    simp only [zero_add, h1, sub_zero, smul_eq_mul] at hs
    have hq := (hs.div (hcont.mono_left nhdsWithin_le_nhds) (by rw [h0]; exact one_ne_zero)).div_const 2
    rw [h0, div_one] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    change t⁻¹ * f' t / f t / 2 = f' t / f t / (2*t)
    simp only [div_eq_mul_inv, mul_inv]
    ring
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun t => f' t / f t) (g' := fun t => 2*t) ?_ ?_ ?_
    ?_ ?_ hd
  · filter_upwards [nhdsWithin_le_nhds hpos] with t ht
    exact (hf t).log ht.ne'
  · exact Eventually.of_forall fun t => by simpa using hasDerivAt_pow 2 t
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero two_ne_zero ht
  · have h := (Real.continuousAt_log (x := f 0) (by rw [h0]; exact one_ne_zero)).tendsto.comp
      hcont.tendsto
    rw [h0, Real.log_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  · have h : Tendsto (fun t : ℝ => t^2) (𝓝 0) (𝓝 (0^2)) := (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at h
    exact h.mono_left nhdsWithin_le_nhds

/-- The second derivative at a minimum equal to one. -/
theorem second_nonneg {f f' : ℝ → ℝ} {c : ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : HasDerivAt f' c 0) (h0 : f 0 = 1) (h1 : f' 0 = 0) (hp : ∀ t, 1 ≤ f t) : 0 ≤ c := by
  have h := ge_of_tendsto' (tendsto_log_quadratic hf hf' h0 h1) fun t =>
    div_nonneg (Real.log_nonneg (hp t)) (sq_nonneg t)
  linarith only [h]

/-- The lower bound by the second derivative. -/
theorem quadratic_le_log {f f' : ℝ → ℝ} {c : ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : HasDerivAt f' c 0) (h0 : f 0 = 1) (h1 : f' 0 = 0) (hp : ∀ t, 0 < f t)
    (hd : ∀ t, f t ^ 4 ≤ f (2*t)) (t : ℝ) : c/2 * t^2 ≤ Real.log (f t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [h0]
    simp
  let g (s : ℝ) := Real.log (f s)
  have hg (s : ℝ) : 4 * g s ≤ g (2*s) := by
    have h := Real.log_le_log (pow_pos (hp s) 4) (hd s)
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  let u (n : ℕ) : ℝ := t * (1/2)^n
  have hu (n : ℕ) : g (u n) * 4^n ≤ g t := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      refine le_trans ?_ ih
      have h := hg (u (n+1))
      rw [show 2 * u (n+1) = u n by unfold u; rw [pow_succ]; ring] at h
      calc
        _ = 4 * g (u (n+1)) * 4^n := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
  have hlim : Tendsto u atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n =>
      mul_ne_zero ht (by positivity)⟩
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num)
      (by norm_num)).const_mul t
    rwa [mul_zero] at h
  have hq := ((tendsto_log_quadratic hf hf' h0 h1).comp hlim).mul_const (t^2)
  refine le_of_tendsto hq (Eventually.of_forall fun n => (le_of_eq ?_).trans (hu n))
  change g (u n) / (u n)^2 * t^2 = _
  have h4 : (u n)^2 * 4^n = t^2 := by
    unfold u
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, mul_assoc, ← mul_pow]
    norm_num
  have hun : u n ≠ 0 := mul_ne_zero ht (by positivity)
  rw [← h4]
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane
end

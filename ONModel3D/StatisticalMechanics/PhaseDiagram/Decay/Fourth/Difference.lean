module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Sample
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.ScalarSource
public import Mathlib.Analysis.Calculus.MeanValue

/-! The rescaled lattice Laplacian of a smooth window converges uniformly to
its Laplacian, summable/double.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth

open Filter InnerProductSpace
open Infrared (step scalarLaplace scalarLaplace_apply)
open scoped Topology ContDiff Laplacian

variable {p : Space → ℝ}

/-- Second difference quotients along a line. -/
theorem second_difference {g g' g'' : ℝ → ℝ} {t ε : ℝ} (ht : 0 ≤ t)
    (h1 : ∀ s, HasDerivAt g (g' s) s) (h2 : ∀ s, HasDerivAt g' (g'' s) s)
    (h : ∀ s, |s| ≤ t → |g'' s - g'' 0| ≤ ε) :
    |g t + g (-t) - 2 * g 0 - t^2 * g'' 0| ≤ 2 * ε * t^2 := by
  let u (s : ℝ) : ℝ := g' s - g' (-s) - 2 * s * g'' 0
  have hu (s : ℝ) : HasDerivAt u (g'' s + g'' (-s) - 2 * g'' 0) s := by
    have := ((h2 s).sub ((h2 (-s)).scomp s (hasDerivAt_neg s))).sub
      (((hasDerivAt_id s).const_mul 2).mul_const (g'' 0))
    refine this.congr_deriv ?_
    simp only [smul_eq_mul]
    ring
  let w (s : ℝ) : ℝ := g s + g (-s) - s^2 * g'' 0
  have hw (s : ℝ) : HasDerivAt w (u s) s := by
    have := ((h1 s).add ((h1 (-s)).scomp s (hasDerivAt_neg s))).sub
      (((hasDerivAt_id s).pow 2).mul_const (g'' 0))
    refine this.congr_deriv ?_
    simp only [smul_eq_mul,u,id]
    push_cast
    ring
  have b1 (s : ℝ) (hs : s ∈ Set.Icc 0 t) : |u s| ≤ 2 * ε * t := by
    have := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le (f := u)
      (C := 2 * ε) (fun x _ => (hu x).hasDerivWithinAt) (fun x hx => ?_)
      (Set.left_mem_Icc.mpr ht) hs
    · have h0 : u 0 = 0 := by simp [u]
      rw [h0,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs.1] at this
      have hε : 0 ≤ ε := (abs_nonneg _).trans (h 0 (by simpa using ht))
      exact this.trans (mul_le_mul_of_nonneg_left hs.2 (by positivity))
    · rw [Real.norm_eq_abs]
      have h1 := abs_le.mp (h x (by rw [abs_of_nonneg hx.1]; exact hx.2))
      have h2 := abs_le.mp (h (-x) (by rw [abs_neg,abs_of_nonneg hx.1]; exact hx.2))
      rw [abs_le]
      constructor <;> linarith
  have := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le (f := w)
    (C := 2 * ε * t) (fun x _ => (hw x).hasDerivWithinAt) b1
    (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  rw [sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht] at this
  refine le_trans (le_of_eq ?_) (this.trans_eq (by ring))
  congr 1
  simp only [w,neg_zero]
  ring

/-- The unit coordinate vector. -/
def unit (l : Fin 3) : Space := EuclideanSpace.basisFun (Fin 3) ℝ l

theorem norm_unit (l : Fin 3) : ‖unit l‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one l

/-- The rescaled second difference in all directions. -/
def stencil (k : ℕ) (p : Space → ℝ) (x : Space) : ℝ :=
  4^k * ∑ l, (p (x + ((1/2:ℝ)^k) • unit l) + p (x + (-((1/2:ℝ)^k)) • unit l) - 2 * p x)

theorem Smooth.stencil_tendsto (hp : Smooth p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x, |stencil k p x - (Δ p) x| ≤ ε := by
  let D (l : Fin 3) (y : Space) : ℝ := fderiv ℝ p y (unit l)
  let E (l : Fin 3) (y : Space) : ℝ := fderiv ℝ (fderiv ℝ p) y (unit l) (unit l)
  have s1 : ContDiff ℝ ∞ (fderiv ℝ p) := hp.smooth.fderiv_right (m := ∞) (by simp)
  have s2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ p)) := s1.fderiv_right (m := ∞) (by simp)
  have hD (l : Fin 3) (y : Space) : HasFDerivAt (D l)
      ((fderiv ℝ (fderiv ℝ p) y).flip (unit l)) y := by
    have := (s1.differentiable (by simp) y).hasFDerivAt.clm_apply (hasFDerivAt_const (unit l) y)
    refine this.congr_fderiv ?_
    ext v
    simp
  have hE (l : Fin 3) : UniformContinuous (E l) := by
    refine HasCompactSupport.uniformContinuous_of_continuous ?_ ?_
    rotate_left
    · exact (s2.continuous.clm_apply continuous_const).clm_apply continuous_const
    · refine (hp.compact.fderiv ℝ).fderiv ℝ |>.comp_left (g := fun T => T (unit l) (unit l)) ?_
      simp
  have hL (y : Space) : (Δ p) y = ∑ l, E l y := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis p (EuclideanSpace.basisFun (Fin 3) ℝ)]
    simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
    rfl
  have hδ (l : Fin 3) : ∀ᶠ k : ℕ in atTop, ∀ x y : Space, dist x y ≤ (1/2:ℝ)^k →
      |E l x - E l y| ≤ ε/6 := by
    obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp (hE l) (ε/6) (by positivity)
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).eventually_lt_const hδ] with k hk x y hxy
    exact (h (hxy.trans_lt hk)).le
  filter_upwards [eventually_all.mpr hδ] with k hk x
  let t : ℝ := (1/2)^k
  have ht : 0 ≤ t := by positivity
  have h4 : (4:ℝ)^k * t^2 = 1 := by
    simp only [t]
    rw [← pow_mul,mul_comm k,pow_mul,← mul_pow]
    norm_num
  have key (l : Fin 3) : |p (x + t • unit l) + p (x + (-t) • unit l) - 2 * p x - t^2 * E l x| ≤
      2 * (ε/6) * t^2 := by
    have line (s : ℝ) : HasDerivAt (fun s : ℝ => x + s • unit l) (unit l) s := by
      simpa using ((hasDerivAt_id s).smul_const (unit l)).const_add x
    have := second_difference (g := fun s => p (x + s • unit l)) (g' := fun s => D l (x + s • unit l))
      (g'' := fun s => E l (x + s • unit l)) (t := t) (ε := ε/6) ht
      (fun s => ((hp.smooth.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s (line s))
      (fun s => (hD l _).comp_hasDerivAt s (line s)) fun s hs => hk l _ _ ?_
    · simpa only [zero_smul,add_zero] using this
    · rw [zero_smul,add_zero,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_unit,mul_one]
      exact hs
  have he : stencil k p x - (Δ p) x = 4^k * ∑ l, (p (x + t • unit l) + p (x + (-t) • unit l) -
      2 * p x - t^2 * E l x) := by
    rw [hL,Finset.sum_sub_distrib,mul_sub,← Finset.mul_sum,← mul_assoc,h4,one_mul]
    rfl
  rw [he,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 4^k)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_card_nsmul _ _ _ fun l _ => key l)) (by positivity)).trans_eq ?_
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  linear_combination ε * h4

theorem dyadic_step (k : ℕ) (x : Site) (l : Fin 3) :
    dyadic k (x + step l) = dyadic k x + ((1/2:ℝ)^k) • unit l ∧
      dyadic k (x - step l) = dyadic k x + (-((1/2:ℝ)^k)) • unit l := by
  constructor <;> ext m <;>
    simp only [PiLp.add_apply,PiLp.smul_apply,dyadic_apply,unit,EuclideanSpace.basisFun_apply,
      EuclideanSpace.single,PiLp.single_apply,Pi.add_apply,Pi.sub_apply,step,Pi.single_apply,
      smul_eq_mul,one_div,inv_pow] <;>
    split_ifs <;> push_cast <;> ring

theorem stencil_support {K : ℝ} (hK : ∀ x, p x ≠ 0 → ‖x‖ ≤ K) (k : ℕ) (x : Space)
    (hx : stencil k p x ≠ 0) : ‖x‖ ≤ K + 1 := by
  by_contra h
  rw [not_le] at h
  refine hx ?_
  have h1 : (1/2:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hz {s : ℝ} (hs : |s| ≤ 1) (l : Fin 3) : p (x + s • unit l) = 0 := by
    by_contra h0
    have h2 := norm_sub_le (x + s • unit l) (s • unit l)
    rw [add_sub_cancel_right,norm_smul,norm_unit,mul_one,Real.norm_eq_abs] at h2
    linarith [hK _ h0]
  have h0 : p x = 0 := by_contra fun h0 => by linarith [hK _ h0]
  rw [stencil]
  simp only [hz (show |((1/2:ℝ)^k)| ≤ 1 by rwa [abs_of_nonneg (by positivity)]),
    hz (show |(-((1/2:ℝ)^k))| ≤ 1 by rwa [abs_neg,abs_of_nonneg (by positivity)]),h0]
  simp

/-- On the lattice the stencil is the lattice Laplacian. -/
theorem sample_stencil (hp : Smooth p) : ∀ᶠ k in atTop,
    sample k (stencil k p) = (-(4:ℝ)^k) • scalarLaplace (sample k p) := by
  obtain ⟨K,hK⟩ := hp.window.support
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_ge_atTop
    (K+1)] with k hk
  ext x
  rw [sample_of_support (stencil_support hK k) hk,Finsupp.smul_apply,scalarLaplace_apply]
  simp only [sample_of_support hK ((le_add_of_nonneg_right zero_le_one).trans hk),
    (dyadic_step k x _).1,(dyadic_step k x _).2,stencil,smul_eq_mul]
  rw [neg_mul,← mul_neg,← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth
end

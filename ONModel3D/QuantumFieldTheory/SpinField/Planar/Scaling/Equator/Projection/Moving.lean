module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Scalar

/-!
# Testing against a moving modular strip vector

The moving probe is the canonical continuation of an arbitrary real
vector. Differentiation uses scalar tests and the uniform bound on
the projected functional, with convergence of the moving slopes.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Scalar

open UniqueCFT.Modular UniqueCFT.Modular.Logarithm ClosedSubmodule Complex Filter
open scoped Topology Real InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : StandardSubspace H} {v : ℝ → H} {B : ℂ → H →L[ℝ] ℂ} {x : H}

def amplitude (S : StandardSubspace H) (B : ℂ → H →L[ℝ] ℂ) (x : H) (z : ℂ) :=
  functional S (B z) (power S x z)

namespace Data

variable (h : Data S v B)

include h

private theorem scalar_cont (y : H) :
    ContinuousOn (fun z => functional S (B z) y) Borchers.strip := by
  simp only [functional_apply, Complex.real_smul]
  exact continuousOn_const.mul ((h.cont _ (proj_mem _ _)).sub
    (continuousOn_const.mul (h.cont _ (proj_mem _ _))))

private theorem scalar_hol (y : H) :
    DifferentiableOn ℂ (fun z => functional S (B z) y) Borchers.interior := by
  simp only [functional_apply, Complex.real_smul]
  exact (differentiable_const _).differentiableOn.mul ((h.hol _ (proj_mem _ _)).sub
    ((differentiable_const _).differentiableOn.mul (h.hol _ (proj_mem _ _))))

private theorem moving {z : ℂ} {l : Filter ℂ} (hl : l ≤ 𝓝[Borchers.strip] z)
    (hz : z ∈ Borchers.strip) {u : ℂ → H} {y : H} (hu : Tendsto u l (𝓝 y)) :
    Tendsto (fun w => functional S (B w) (u w)) l (𝓝 (functional S (B z) y)) := by
  obtain ⟨C, _, hc⟩ := h.estimate
  have ht : Tendsto (fun w => functional S (B w) (u w - y)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hu).const_mul C)
    filter_upwards [show Borchers.strip ∈ l from hl self_mem_nhdsWithin] with w hw
    exact hc w hw _
  simpa only [map_sub, sub_add_cancel, zero_add] using
    ht.add ((h.scalar_cont y z hz).mono_left hl)

theorem continuous (hx : x ∈ S.toClosedSubmodule) : ContinuousOn (amplitude S B x) Borchers.strip :=
  fun z hz => h.moving le_rfl hz ((power_analytic (Graph.fixed hx)).2 z hz)

theorem analytic (hx : x ∈ S.toClosedSubmodule) :
    DifferentiableOn ℂ (amplitude S B x) Borchers.interior := by
  intro z hz
  have hm := Borchers.interior_open.mem_nhds hz
  have hs := Borchers.interior_le.trans Borchers.punctured_le
  have hl : 𝓝[≠] z ≤ 𝓝[Borchers.strip] z := by
    rw [nhdsWithin_eq_nhds.mpr (Filter.mem_of_superset hm hs)]
    exact nhdsWithin_le_nhds
  have ht := h.moving hl (hs hz)
    (((power_analytic (Graph.fixed hx)).1 z hz).differentiableAt hm).hasDerivAt.tendsto_slope
  have ha := ((h.scalar_hol (power S x z) z hz).differentiableAt hm).hasDerivAt.tendsto_slope
  refine (hasDerivAt_iff_tendsto_slope.mpr
    ((ht.add ha).congr' ?_)).differentiableAt.differentiableWithinAt
  refine .of_forall fun w => ?_
  simp only [amplitude, slope_def_module, map_smul, map_sub, ← smul_add, sub_add_sub_cancel]

theorem bottom (hx : x ∈ S.toClosedSubmodule) (t : ℝ) :
    amplitude S B x t = ⟪motion S t (flip S x), v t⟫_ℂ := by
  rw [amplitude, power_real (Graph.fixed hx), h.base, flip_motion]

omit h in
theorem top (hx : x ∈ S.toClosedSubmodule) (t : ℝ) :
    amplitude S B x (t + π * I) = B (t + π * I) (modulus S (motion S t x)) := by
  rw [amplitude, power_top (Graph.fixed hx), functional_polar _ (motion_mem hx t)]

theorem constant (hx : x ∈ S.toClosedSubmodule) (t : ℝ) :
    amplitude S B x t = amplitude S B x (π * I) := by
  obtain ⟨C, hc, hb⟩ := h.estimate
  have h₁ (z) (hz : z ∈ Borchers.strip) : ‖amplitude S B x z‖ ≤ C * ‖x‖ :=
    (hb z hz _).trans (mul_le_mul_of_nonneg_left
      ((power_le (Graph.fixed hx) hz).trans (max_self _).le) hc)
  have h₂ (t : ℝ) : (amplitude S B x t).im = 0 := by
    have hm := polar_mem (modulus_real (motion_mem hx t))
    rw [polar_modulus, flip_motion] at hm
    rw [h.bottom hx, ← inner_conj_symm, conj_im,
      mem_symplComp_iff.mp hm _ (h.real t), neg_zero]
  have h₃ (t : ℝ) : (amplitude S B x (t + π * I)).im = 0 := by
    rw [top hx t]
    exact h.upper _ _ (modulus_real (motion_mem hx t))
  have h₄ : Continuous (fun s : ℝ => amplitude S B x s) :=
    (h.continuous hx).comp_continuous continuous_ofReal (fun _ => ⟨le_rfl, Real.pi_pos.le⟩)
  refine (dense_compl_singleton (0 : ℝ)).induction ?_ (isClosed_eq h₄ continuous_const) t
  intro s hs
  exact (strip_real_constant (h.analytic hx) ((h.continuous hx).mono Borchers.punctured_le)
    (C := C * ‖x‖) (fun z hl hr _ => h₁ z ⟨hl, hr⟩)
    (fun u _ => h₂ u) h₃ s hs).1

end Data
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Scalar
end

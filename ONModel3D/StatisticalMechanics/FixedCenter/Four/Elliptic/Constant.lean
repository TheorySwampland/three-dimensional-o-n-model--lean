module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic.Cutoff

/-! The weak derivatives vanish in every coordinate. Each smooth
regularization is constant, and the normalized bumps recover the
original locally integrable function almost everywhere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic

open MeasureTheory Filter
open scoped Topology Convolution

variable {ι : Type} [Fintype ι] {f ρ : (ι → ℝ) → ℝ}

theorem ae_conv (hf : LocallyIntegrable f volume) :
    ∀ᵐ x, Tendsto (fun n => conv f (core ι n) x) atTop (𝓝 (f x)) := by
  let b n := bump ι (scale n) (scale_pos n)
  have hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := by
    change Tendsto (fun n => 2 * scale n) atTop (𝓝 0)
    simpa only [mul_zero] using scale_zero.const_mul 2
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    hb (K := 2) (Eventually.of_forall fun _ => le_rfl) hf
  filter_upwards [h] with x hx
  refine hx.congr fun n => ?_
  rw [convolution_eq_swap, conv]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm, core, b]

variable [DecidableEq ι] {A : ι → (ι → ℝ) → ℝ}

theorem const_of_D_zero {g : (ι → ℝ) → ℝ} (hg : Differentiable ℝ g)
    (hz : ∀ i x, D i g x = 0) (x y : ι → ℝ) : g x = g y := by
  refine is_const_of_fderiv_eq_zero hg (fun z => ?_) x y
  ext v
  have he : v = ∑ i, v i • (Pi.single i 1 : ι → ℝ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [he, map_sum, zero_apply]
  exact Finset.sum_eq_zero fun i _ => by
    rw [map_smul, show fderiv ℝ g z (Pi.single i 1) = 0 from hz i z, smul_zero]

theorem Harmonic.ae_const (h : Harmonic A f) (ha : ∀ i, ContDiff ℝ 1 (A i))
    (hp : ∀ i x, 0 < A i x) (hc : ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, A i x ≤ C * ρ x)
    (hf : LocalSq f) (hi : Integrable (fun x => ρ x * f x^2)) :
    ∃ c : ℝ, ∀ᵐ x, f x = c := by
  have hs (n : ℕ) (i : ι) (x : ι → ℝ) : D i (conv f (core ι n)) x = 0 := by
    have hk := smooth_core ι n
    have he := h.test_zero ha hp hc hf hi (c1 (smooth_reflect hk x))
      (compact_reflect (compact_core ι n) x) i
    simp only [D_reflect ((c1 hk).differentiable one_ne_zero), mul_neg, integral_neg,
      neg_eq_zero] at he
    rw [D_conv hf.locallyIntegrable (c1 hk) (compact_core ι n)]
    exact he
  have he (n : ℕ) := const_of_D_zero ((c1 (smooth_conv hf.locallyIntegrable
    (smooth_core ι n) (compact_core ι n))).differentiable one_ne_zero) (hs n)
  have ht := ae_conv hf.locallyIntegrable
  obtain ⟨x,hx⟩ := ht.exists
  refine ⟨f x,?_⟩
  filter_upwards [ht] with y hy
  exact tendsto_nhds_unique hy (hx.congr fun n => he n x y)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic
end

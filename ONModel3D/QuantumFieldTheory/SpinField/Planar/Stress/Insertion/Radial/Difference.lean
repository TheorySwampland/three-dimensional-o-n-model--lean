module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Space
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! A Hilbert-valued curve whose scalar products are jointly smooth is
differentiable. Apply the real mean value theorem in each argument of
the Gram kernel to prove the Cauchy criterion for the difference quotients. -/

namespace Gram

private theorem mean_value {f d : ℝ → ℝ} {t : ℝ} (ht : t ≠ 0)
    (h : ∀ u ∈ Set.uIcc 0 t, HasDerivAt f (d u) u) :
    ∃ u ∈ Set.uIcc 0 t, (f t - f 0) / t = d u := by
  have hd : DifferentiableOn ℝ f (Set.uIcc 0 t) :=
    fun u hu => (h u hu).differentiableAt.differentiableWithinAt
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · rw [Set.uIcc_of_ge hneg.le] at h hd ⊢
    obtain ⟨u, hu, he⟩ := exists_deriv_eq_slope f hneg hd.continuousOn
      (hd.mono Set.Ioo_subset_Icc_self)
    refine ⟨u, Set.Ioo_subset_Icc_self hu, ?_⟩
    rw [← (h u (Set.Ioo_subset_Icc_self hu)).deriv, he, zero_sub, div_neg, ← neg_div,
      neg_sub]
  rw [Set.uIcc_of_le hpos.le] at h hd ⊢
  obtain ⟨u, hu, he⟩ := exists_deriv_eq_slope f hpos hd.continuousOn
    (hd.mono Set.Ioo_subset_Icc_self)
  refine ⟨u, Set.Ioo_subset_Icc_self hu, ?_⟩
  rw [← (h u (Set.Ioo_subset_Icc_self hu)).deriv, he, sub_zero]


private theorem deriv_fst {g : ℝ × ℝ → ℝ} {x y : ℝ} (h : DifferentiableAt ℝ g (x,y)) :
    HasDerivAt (fun u => g (u,y)) (fderiv ℝ g (x,y) (1,0)) x := by
  have hu : HasDerivAt (fun u : ℝ => (u,y)) (1,0) x := by
    simpa using ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const y x)).hasDerivAt
  exact h.hasFDerivAt.comp_hasDerivAt x hu

private theorem deriv_snd {g : ℝ × ℝ → ℝ} {x y : ℝ} (h : DifferentiableAt ℝ g (x,y)) :
    HasDerivAt (fun v => g (x,v)) (fderiv ℝ g (x,y) (0,1)) y := by
  have hv : HasDerivAt (fun v : ℝ => (x,v)) (0,1) y := by
    simpa using ((hasFDerivAt_const (𝕜 := ℝ) x y).prodMk (hasFDerivAt_id y)).hasDerivAt
  exact h.hasFDerivAt.comp_hasDerivAt y hv

private theorem mean_box {g : ℝ × ℝ → ℝ} {t s : ℝ} (ht : t ≠ 0) (hs : s ≠ 0)
    (hg : ∀ u ∈ Set.uIcc 0 t, ∀ v ∈ Set.uIcc 0 s, ContDiffAt ℝ 2 g (u,v)) :
    ∃ u ∈ Set.uIcc 0 t, ∃ v ∈ Set.uIcc 0 s,
      ((g (t,s) - g (t,0)) - (g (0,s) - g (0,0))) / t / s =
        fderiv ℝ (fun z => fderiv ℝ g z (1,0)) (u,v) (0,1) := by

  let d := fun z => fderiv ℝ g z (1,0)
  have h (u) (hu : u ∈ Set.uIcc 0 t) :
      HasDerivAt (fun a => g (a,s) - g (a,0)) (d (u,s) - d (u,0)) u :=
    (deriv_fst ((hg u hu s Set.right_mem_uIcc).differentiableAt (by norm_num))).sub
      (deriv_fst ((hg u hu 0 Set.left_mem_uIcc).differentiableAt (by norm_num)))
  obtain ⟨u,hu,he⟩ := mean_value ht h
  refine ⟨u,hu,?_⟩
  rw [he]
  apply mean_value hs
  intro v hv
  have hd : ContDiffAt ℝ 1 d (u,v) :=
    ((hg u hu v hv).fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).clm_apply contDiffAt_const
  exact deriv_snd (hd.differentiableAt one_ne_zero)

private theorem near_interval {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (0 : ℝ), P t) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 ∧ ∀ u ∈ Set.uIcc 0 t, P u := by
  have hu : Tendsto (fun t : ℝ => Set.uIcc (0 : ℝ) t) (𝓝[≠] 0) (𝓝 0).smallSets :=
    tendsto_const_nhds.uIcc (tendsto_id.mono_left nhdsWithin_le_nhds)
  exact (show ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 from self_mem_nhdsWithin).and
    (hu.eventually (p := fun s => ∀ u ∈ s, P u) (eventually_smallSets.mpr ⟨_, h, fun _ hs _ ha => hs ha⟩))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def diff (f : ℝ → H) (t : ℝ) : H := t⁻¹ • (f t - f 0)

private theorem inner_diff {f : ℝ → H}
    (h : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => ⟪f z.1, f z.2⟫_ℝ) (0,0)) :
    ∃ c : ℝ, Tendsto (fun z : ℝ × ℝ => ⟪diff f z.1, diff f z.2⟫_ℝ)
      ((𝓝[≠] 0) ×ˢ (𝓝[≠] 0)) (𝓝 c) := by
  let g := fun z : ℝ × ℝ => ⟪f z.1, f z.2⟫_ℝ
  let b := fun z => fderiv ℝ (fun p => fderiv ℝ g p (1,0)) z (0,1)
  have hb : ContDiffAt ℝ ∞ b (0,0) :=
    (((h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).fderiv_right
      (m := ∞) (by simp)).clm_apply contDiffAt_const
  refine ⟨b (0,0), tendsto_def.mpr fun s hs => ?_⟩
  have he : ∀ᶠ z in 𝓝 ((0,0) : ℝ × ℝ), ContDiffAt ℝ 2 g z ∧ b z ∈ s :=
    ((h.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp)).and
      (hb.continuousAt hs)

  rw [nhds_prod_eq] at he
  obtain ⟨_, ha, _, hb', hh⟩ := eventually_prod_iff.mp he
  filter_upwards [(near_interval ha).prod_mk (near_interval hb')] with z hz
  obtain ⟨t,ht,u,hu,hq⟩ := mean_box (g := g) hz.1.1 hz.2.1
    (fun a h₁ c h₂ => (hh (hz.1.2 _ h₁) (hz.2.2 _ h₂)).1)
  have hi : ⟪diff f z.1, diff f z.2⟫_ℝ = b (t,u) := by
    refine Eq.trans ?_ hq
    simp only [diff, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      inner_sub_right, g, div_eq_mul_inv]
    ring
  change ⟪diff f z.1, diff f z.2⟫_ℝ ∈ s
  rw [hi]
  exact (hh (hz.1.2 t ht) (hz.2.2 u hu)).2

private theorem cauchy_of_inner {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → H}
    {c : ℝ} (h : Tendsto (fun z : ι × ι => ⟪u z.1, u z.2⟫_ℝ) (l ×ˢ l) (𝓝 c)) :
    Cauchy (map u l) := by
  refine cauchy_map_iff.mpr ⟨inferInstance, tendsto_uniformity_iff_dist_tendsto_zero.mpr ?_⟩
  have hn : Tendsto (fun z => ‖u z‖^2) l (𝓝 c) := by
    simpa only [Function.comp_def, id_eq, real_inner_self_eq_norm_sq] using
      h.comp (tendsto_id.prodMk tendsto_id)
  have hz := (hn.comp tendsto_fst).sub (h.const_mul 2) |>.add (hn.comp tendsto_snd)
  rw [show c - 2 * c + c = 0 by ring] at hz

  simpa only [Function.comp_apply, dist_eq_norm, ← norm_sub_sq_real,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hz.sqrt

theorem differentiable_curve [CompleteSpace H] {f : ℝ → H}
    (h : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => ⟪f z.1, f z.2⟫_ℝ) (0,0)) :
    DifferentiableAt ℝ f 0 := by
  obtain ⟨_, he⟩ := inner_diff h
  obtain ⟨v,hv⟩ := CompleteSpace.complete (cauchy_of_inner he)
  have ht : Tendsto (diff f) (𝓝[≠] (0:ℝ)) (𝓝 v) := hv
  have hd : HasDerivAt f v 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add]
    exact ht
  exact hd.differentiableAt

end Gram

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

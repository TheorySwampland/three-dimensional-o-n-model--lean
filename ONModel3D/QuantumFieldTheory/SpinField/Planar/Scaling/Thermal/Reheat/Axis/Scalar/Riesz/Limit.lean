module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Riesz
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Ring

/-! Bounded magnetic readings pass to a pointwise limit. A double
Gram limit also gives convergence inside the closed probe span. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Filter Set
open scoped InnerProductSpace Topology

variable {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {l : Filter κ} [l.NeBot] {w : ι → E} {v : κ → E} {f : ι → ℂ}

theorem bounded_of_tendsto {C : ℝ}
    (hf : ∀ p, Tendsto (fun k => ⟪v k, w p⟫_ℂ) l (𝓝 (f p)))
    (hb : ∀ ε > (0:ℝ), ∀ᶠ k in l, ‖v k‖ ≤ C + ε) :
    Bounded w f C := by
  intro c
  let z := Finsupp.linearCombination ℂ w c
  have ht : Tendsto (fun k => ⟪v k, z⟫_ℂ) l (𝓝 (Finsupp.linearCombination ℂ f c)) := by
    simp only [z, Finsupp.linearCombination_apply, Finsupp.sum, inner_sum, inner_smul_right,
      smul_eq_mul]
    exact tendsto_finsetSum c.support fun p _ => (hf p).const_mul (c p)
  have hc : Continuous (fun ε : ℝ => (C + ε) * ‖z‖) :=
    (continuous_const.add continuous_id).mul continuous_const
  have hlim : Tendsto (fun ε : ℝ => (C + ε) * ‖z‖) (𝓝[>] 0) (𝓝 (C * ‖z‖)) := by
    simpa only [add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine le_of_tendsto ht.norm ?_
  filter_upwards [hb ε hε] with k hk
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))

theorem exists_of_gram_tendsto [CompleteSpace E] {L : ℝ}
    (hv : ∀ᶠ k in l, v k ∈ (Submodule.span ℂ (range w)).topologicalClosure)
    (hf : ∀ p, Tendsto (fun k => ⟪v k, w p⟫_ℂ) l (𝓝 (f p)))
    (hg : Tendsto (fun z : κ × κ => ⟪v z.1, v z.2⟫_ℂ) (l ×ˢ l) (𝓝 (L:ℂ))) :
    ∃ x ∈ (Submodule.span ℂ (range w)).topologicalClosure,
      ‖x‖^2 = L ∧ ∀ p, ⟪x, w p⟫_ℂ = f p := by
  have hr : Tendsto (fun z : κ × κ => (⟪v z.1, v z.2⟫_ℂ).re) (l ×ˢ l) (𝓝 L) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp hg
  have hself (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  have hn : Tendsto (fun k => ‖v k‖^2) l (𝓝 L) := by
    simpa only [Function.comp_def, id_eq, hself] using hr.comp (tendsto_id.prodMk tendsto_id)
  have hc : Cauchy (map v l) := by
    refine cauchy_map_iff'.mpr (tendsto_uniformity_iff_dist_tendsto_zero.mpr ?_)
    have hz := (hn.comp tendsto_fst).sub (hr.const_mul 2) |>.add (hn.comp tendsto_snd)
    rw [show L - 2 * L + L = 0 by ring] at hz
    have hsub (z : κ × κ) :
        ‖v z.1 - v z.2‖^2 = ‖v z.1‖^2 - 2 * (⟪v z.1, v z.2⟫_ℂ).re + ‖v z.2‖^2 :=
      norm_sub_sq (𝕜 := ℂ) _ _
    simpa only [Function.comp_apply, dist_eq_norm, ← hsub,
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hz.sqrt
  obtain ⟨x, hx⟩ := cauchy_map_iff_exists_tendsto.mp hc
  have hclosed := (Submodule.span ℂ (range w)).isClosed_topologicalClosure
  refine ⟨x, hclosed.mem_of_tendsto hx hv, tendsto_nhds_unique (hx.norm.pow 2) hn, fun p => ?_⟩
  exact tendsto_nhds_unique (hx.inner (𝕜 := ℂ) tendsto_const_nhds) (hf p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

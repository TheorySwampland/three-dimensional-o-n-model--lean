module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic.Definition
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! Real square integrals and continuity in square mean of translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic

open MeasureTheory Filter
open scoped Topology

section Square

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
  {u v : Lp ℝ 2 μ} {f g : X → ℝ}

theorem inner_eq (hu : ⇑u =ᵐ[μ] f) (hv : ⇑v =ᵐ[μ] g) :
    inner ℝ u v = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu,hv] with x hx hy
  rw [Real.inner_apply, hx, hy]

theorem norm_sq_eq (hu : ⇑u =ᵐ[μ] f) : ‖u‖^2 = ∫ x, f x^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_eq hu hu]
  simp only [sq]

theorem sq_integral_mul_le (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ)^2 ≤ (∫ x, f x^2 ∂μ) * (∫ x, g x^2 ∂μ) := by
  rw [← inner_eq hf.coeFn_toLp hg.coeFn_toLp, ← norm_sq_eq hf.coeFn_toLp,
    ← norm_sq_eq hg.coeFn_toLp, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _

end Square

variable {ι : Type} [Fintype ι]
variable {f : (ι → ℝ) → ℝ}

theorem translate_sq_continuous (hf : MemLp f 2) :
    Continuous fun z : (ι → ℝ) => ∫ x, (f (x-z) - f x)^2 := by
  let t (z : (ι → ℝ)) : C((ι → ℝ), (ι → ℝ)) := ⟨fun x => x-z, continuous_id.sub continuous_const⟩
  have ht : Continuous t := ContinuousMap.continuous_of_continuous_uncurry t
    (continuous_snd.sub continuous_fst)
  have hp (z : (ι → ℝ)) : MeasurePreserving (t z) volume volume :=
    measurePreserving_sub_right _ _
  let F := hf.toLp f
  have hc : Continuous fun z => Lp.compMeasurePreserving (t z) (hp z) F :=
    continuous_const.compMeasurePreservingLp ht hp (by simp)
  refine ((hc.sub (continuous_const (y := F))).norm.pow 2).congr fun z => norm_sq_eq ?_
  have he : ⇑F =ᵐ[volume] f := hf.coeFn_toLp
  filter_upwards [Lp.coeFn_sub (Lp.compMeasurePreserving (t z) (hp z) F) F,
    Lp.coeFn_compMeasurePreserving F (hp z), (hp z).quasiMeasurePreserving.ae_eq_comp he, he]
    with x h1 h2 h3 h4
  rw [Pi.sub_apply, h1, Pi.sub_apply, h2, h3, h4]
  rfl

theorem translate_sq_tendsto (hf : MemLp f 2) :
    Tendsto (fun z : (ι → ℝ) => ∫ x, (f (x-z) - f x)^2) (𝓝 0) (𝓝 0) := by
  simpa using (translate_sq_continuous hf).tendsto 0

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic
end

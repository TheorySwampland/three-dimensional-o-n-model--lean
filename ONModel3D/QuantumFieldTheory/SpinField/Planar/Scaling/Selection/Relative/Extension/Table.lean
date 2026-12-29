module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Uniform

/-! Realize the simultaneous lifts on the actual supremum table.
Only the emitted scalar coefficients and the drift are required
to be real. Complex stationary jets are retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension

open MvPowerSeries Module Filter Selection.Valuation Selection.Projection BoundedContinuousFunction
open UniqueCFT.Rigidity.Approx
open UniqueCFT.Rigidity.Arc (complexSeries scalar)
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : ι → MvPowerSeries ι ℝ}
    {g : (ι → ℝ) → ℝ} {q : Formal ι}

private theorem scalar_of_eval (hg : AnalyticAt ℝ g 0) (hq : Conv q)
    (he : ∀ᶠ x in 𝓝 0, g x = (eval q x).re) : scalar g = realSeries q := by
  apply Conv.eval_injective (conv_taylor hg) (conv_realSeries hq)
  filter_upwards [eval_taylor hg,he,hq.hasSum] with x hx h hs
  rw [hx,h]
  unfold eval
  rw [Complex.re_tsum hs.summable,Complex.ofReal_tsum]
  apply tsum_congr
  intro d
  have hr : (∏ i, (x i : ℂ)^d i) = ((∏ i, x i ^ d i : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    simp only [Complex.ofReal_pow]
  rw [coeff_realSeries,hr,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,Complex.ofReal_mul]

variable {Ω E : Type*} [TopologicalSpace Ω] [DiscreteTopology Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : E →ₗ[ℝ] Formal ι}

/-- Read the coordinates after the common radius is fixed. -/
theorem table (hc : ∀ d, Continuous fun x => coeff d (p x))
    (h : ∀ x, ∃ q : convergent ι, p x - inclusion ι q ∈
      forceIdeal (fun i => complexSeries ι (F i)))
    (u : Ω → E) (hu : ∀ w, ‖u w‖ ≤ 1) (hr : ∀ w, realSeries (p (u w)) = p (u w)) :
    ∃ Z : (ι → ℝ) → Ω →ᵇ ℝ, AnalyticAt ℝ Z 0 ∧
      ∀ w, p (u w) - scalar (fun x => Z x w) ∈ forceIdeal (fun i => complexSeries ι (F i)) := by
  obtain ⟨K,hK,D,hD,hs⟩ := uniform hc h
  choose f hf he using fun w => hs (u w) (hu w)
  obtain ⟨r,hr',B,hB,hb⟩ := bound hK hD he
  obtain ⟨v,hv,hv'⟩ := assemble hr' hB hb
  have ha : AnalyticAt ℝ v.sum 0 := (v.hasFPowerSeriesOnBall hv).analyticAt
  refine ⟨v.sum,ha,fun w => ?_⟩
  let L : (Ω →ᵇ ℝ) →L[ℝ] ℝ := evalCLM ℝ w
  have hg : AnalyticAt ℝ (fun x => v.sum x w) 0 := (L.analyticAt _).comp ha
  have hm := realSeries_mem_forceIdeal (hf w)
  rw [map_sub,hr,← scalar_of_eval hg ⟨r,hr',B,hb w⟩ (hv' w)] at hm
  exact hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension
end

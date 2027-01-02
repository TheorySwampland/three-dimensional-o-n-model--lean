module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Smooth.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Kernel.Limit

/-! An estimate on one neighborhood of the prescribed points works for
all independent choices of sufficiently narrow positive windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer.Smooth

open Critical Reference MeasureTheory Filter Finset
open Critical.Interaction (Kernel)
open QFTInfra.Foundation (Config radius)
open Chain.Scale.Report.Gain.Joining.Spherical (Data)
open Stress.Multiple.Expansion.Window (Block)
open Recovery.Layer.Match
open Letter.Period.Magnetic.Initial (smearing)
open scoped Topology Classical

variable {μ : FieldLaw 2} {K : Kernel 2} {δ : ℝ} {ψ : RealTest} {Q : FieldLaw 2}
    {n : ℕ} {D : Fin n → ℝ} {b : Block}

theorem estimate (s : Data μ K δ) (hψ : Pack.Probe Q ψ) (hb : b.compact)
    (c : Fin n → Fin 2) (x : Config 2 n) (hD : ∀ i, 0 < D i)
    (hc : ContinuousAt (smearing K b n c) x) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ t : Fin n → ℕ, (∀ i, N ≤ t i) →
      |(∫ ω, b.value ω * ∏ i, smooth ψ δ (D i) (x i) (zoom (t i)) (c i) ω ∂μ.toMeasure) -
        weightedKernel (smearing K b) δ c D x| ≤ ε := by
  let G := weightedKernel (smearing K b) δ c D
  have hg : ContinuousAt G x := continuousAt_const.mul hc
  obtain ⟨R,hR,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Metric.tendsto_nhds.mp hg.tendsto ε hε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (zoom_zero.eventually_le_const hR)
  refine ⟨N,fun t ht => ?_⟩
  let r := fun i => zoom (t i)
  obtain ⟨hi,he⟩ := moment s hψ hb c x r hD
  have hw := weights_integrable hψ δ x r
  have hm (a : ℝ) : (∫ X, a * weights δ ψ x r X) = a := by
    rw [integral_const_mul,weights_total hψ,mul_one]
  rw [he,← hm (weightedKernel (smearing K b) δ c D x),
    ← integral_sub hi (hw.const_mul (weightedKernel (smearing K b) δ c D x)),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hw.const_mul ε) (.of_forall fun X => ?_)).trans_eq (hm ε)
  rw [Real.norm_eq_abs,← sub_mul,abs_mul,abs_of_nonneg (weights_nonneg hψ δ x r X)]
  by_cases hz : weights δ ψ x r X = 0
  · simp only [hz,mul_zero,le_refl]
  have hh : X ∈ Metric.closedBall x R := by
    rw [Metric.mem_closedBall,dist_pi_le_iff hR.le]
    intro i
    rw [dist_eq_norm]
    exact (Collision.norm_le_radius _).trans ((weights_support hψ hz i).trans (hN _ (ht i)))
  exact mul_le_mul_of_nonneg_right ((Real.dist_eq _ _).symm.trans_le (hball hh).le)
    (weights_nonneg hψ δ x r X)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer.Smooth
end

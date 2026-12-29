module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Pairing a packet and passing to its scalar limit

The two integrations are independent. Their inner product is bounded
by the product of the two integrable norm functions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ρ : Measure Y}

theorem inner_product {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [IsFiniteMeasure μ] [IsFiniteMeasure ρ] {F : X → H} {G : Y → H}
    (hF : Integrable F μ) (hG : Integrable G ρ) :
    ⟪∫ x, F x ∂μ, ∫ y, G y ∂ρ⟫_ℝ = ∫ z, ⟪F z.1, G z.2⟫_ℝ ∂μ.prod ρ := by
  have hi : Integrable (fun z => ⟪F z.1, G z.2⟫_ℝ) (μ.prod ρ) :=
    (hF.norm.mul_prod hG.norm).mono'
      ((hF.comp_fst ρ).aestronglyMeasurable.inner (hG.comp_snd μ).aestronglyMeasurable)
      (.of_forall fun z => norm_inner_le_norm _ _)
  rw [integral_prod _ hi, real_inner_comm, ← integral_inner hF]
  exact integral_congr_ae (.of_forall fun x =>
    (real_inner_comm (F x) _).trans (integral_inner hG (F x)).symm)

theorem bounded_limit {F : ℕ → X → ℝ} {g h : X → ℝ} (hm : ∀ k, Integrable (F k) μ)
    (hc : ∀ x, Tendsto (fun k => F k x) atTop (𝓝 (g x))) (hh : Integrable h μ)
    (hb : ∀ᶠ k in atTop, ∀ x, |F k x| ≤ h x) :
    Tendsto (fun k => ∫ x, F k x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) :=
  tendsto_integral_filter_of_dominated_convergence h
    (.of_forall fun k => (hm k).aestronglyMeasurable)
    (hb.mono fun _ hk => .of_forall fun x => by rw [Real.norm_eq_abs]; exact hk x)
    hh (.of_forall hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end

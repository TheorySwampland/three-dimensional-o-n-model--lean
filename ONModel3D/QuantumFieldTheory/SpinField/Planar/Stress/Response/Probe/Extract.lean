module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Unmark

/-! Cancel the product mean after the two added report noises have
been removed. The resulting centered local reading is paired with the
two original magnetic coordinates in their physical units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Mesh Posterior
open Chain.Detector (joint)


variable {I J : Type} [Fintype I] [Fintype J] {ν : Grid.Law} {X : Observable}
    {Z : Sample J → ℝ} {x y : Point 2}

def mean (Z : Sample J → ℝ) : Observable :=
  fun σ => ∫ ξ, Z (σ,ξ) ∂Grid.noise J

theorem centered_identity (hZ : MemLp Z 2 (joint ν J).toMeasure) (hX : Continuous X) :
    (∫ p, Z p * (X p.1 - ∫ σ, X σ ∂ν.toMeasure) ∂(joint ν J).toMeasure) =
      ∫ σ, Grid.centered ν (mean Z) σ * X σ ∂ν.toMeasure := by
  let m := ∫ σ, X σ ∂ν.toMeasure
  have hz : Integrable Z (ν.toMeasure.prod (Grid.noise J)) := hZ.integrable (by norm_num)
  have hm : Integrable (mean Z) ν.toMeasure := hz.integral_prod_left
  obtain ⟨D, hd⟩ := isCompact_univ.exists_bound_of_continuousOn hX.continuousOn
  have hp : Integrable (fun p => Z p * X p.1) (ν.toMeasure.prod (Grid.noise J)) :=
    hz.mul_bdd (hX.comp continuous_fst).aestronglyMeasurable
      (c := D) (.of_forall fun p => hd _ (Set.mem_univ p.1))
  have hi : Integrable (fun σ => mean Z σ * X σ) ν.toMeasure :=
    hm.mul_bdd hX.aestronglyMeasurable (c := D) (.of_forall fun σ => hd _ (Set.mem_univ σ))
  have hj := (hX.integrable_of_hasCompactSupport (μ := ν.toMeasure) (.of_compactSpace _)).const_mul (∫ σ, mean Z σ ∂ν.toMeasure)
  change (∫ p, Z p * (X p.1 - m) ∂ν.toMeasure.prod (Grid.noise J)) = _
  simp only [mul_sub, Grid.centered, sub_mul]
  rw [integral_sub hp (hz.mul_const m), integral_sub hi hj, integral_mul_const, integral_const_mul,
    integral_prod _ hp, integral_prod _ hz]
  simp only [integral_mul_const]
  rfl

def signalProduct (z : Spacing → Spacing) (b : Spacing) (h : ℝ) (x y : Point 2) : Observable :=
  fun σ => signal z b h x σ * signal z b h y σ

theorem continuous_signalProduct (z : Spacing → Spacing) (b : Spacing) (h : ℝ)
    (x y : Point 2) : Continuous (signalProduct z b h x y) :=
  (continuous_slice (continuous_signal z b h) x).mul (continuous_slice (continuous_signal z b h) y)

def meanProduct (ν : Grid.Law) (z : Spacing → Spacing) (b : Spacing) (h c : ℝ)
    (x y : Point 2) : ℝ := c ^ 2 * ∫ σ, signalProduct z b h x y σ ∂ν.toMeasure

omit [Fintype I] in
theorem pure_eq (T : Grid.Table I) (z : Spacing → Spacing)
    (b : Spacing) (h c : ℝ) (x y : Point 2) (σ : SpinConfiguration 2) :
    pure (extend T z b h c x y) σ = c ^ 2 * signalProduct z b h x y σ := by
  change (c * signal z b h x σ) * (c * signal z b h y σ) = _
  unfold signalProduct
  ring

theorem ordinary_pair {T : Grid.Table I} (hT : FiniteMoment ν T)
    (z : Spacing → Spacing) (b : Spacing) (h c : ℝ) (x y : Point 2)
    (e : J ↪ I ⊕ Fin 2) (he : ∀ i j, e i ≠ .inr j) (hZ : MemLp Z 2 (joint ν J).toMeasure) :
    let U := extend T z b h c x y
    let F := fun p => Z (Mesh.Root.Trim.restrict e p) * (product U p - meanProduct ν z b h c x y)
    Integrable F (joint ν (I ⊕ Fin 2)).toMeasure ∧
      (∫ p, F p ∂(joint ν (I ⊕ Fin 2)).toMeasure) =
        c ^ 2 * ∫ σ, Grid.centered ν (mean Z) σ * signalProduct z b h x y σ ∂ν.toMeasure := by
  intro U F
  obtain ⟨hi, hh⟩ := unmark_restrict (hT.extend z b h c x y) (meanProduct ν z b h c x y) e he hZ
  refine ⟨hi, hh.trans ?_⟩
  rw [← centered_identity hZ (continuous_signalProduct z b h x y), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [pure_eq, meanProduct, ← mul_sub, mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end

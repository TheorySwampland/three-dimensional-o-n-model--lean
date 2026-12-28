module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Prior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Entropy
import Mathlib.Tactic.Ring

/-! The increase in mean divergence from replacing a mixture density
by any other prior is exactly the divergence of the two priors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Transfer.Change

open MeasureTheory Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]

theorem center {π : Measure Z} [IsProbabilityMeasure π] {f : Z → ℝ}
    (hf : Continuous f) (hp : ∀ z, 0 < f z) {a b : ℝ} (ha : 0 < a)
    (hm : (∫ z, f z ∂π) = a) :
    (∫ z, delta (f z) b ∂π) = (∫ z, delta (f z) a ∂π) + delta a b := by
  have hi := (continuous_delta hf continuous_const hp (fun _ => ha)).integrable_of_hasCompactSupport
    (μ := π) (.of_compactSpace _)
  have ht : Integrable (fun z => f z * (Real.log a - Real.log b)) π :=
    (hf.integrable_of_hasCompactSupport (.of_compactSpace _)).mul_const _
  have he (z) : delta (f z) b =
      delta (f z) a + f z * (Real.log a - Real.log b) + (b - a) := by
    unfold delta
    ring
  simp_rw [he]
  have hs : Integrable (fun z => delta (f z) a + f z * (Real.log a - Real.log b)) π := hi.add ht
  rw [integral_add hs (integrable_const _),integral_add hi ht,
    integral_mul_const,hm,integral_const,probReal_univ,one_smul]
  unfold delta
  ring

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Z] [SecondCountableTopology Y]
    {ρ : Measure Z} {μ : Measure Y} [IsFiniteMeasure ρ] [IsFiniteMeasure μ]

theorem decompose (w : Prior ρ) (g h : Prior μ) {k : Z → Y → ℝ}
    (hk : Continuous k.uncurry) (hp : ∀ z y, 0 < k z y) (hm : ∀ y, w.out k y = g.d y) :
    (∫ z, divergence μ (k z) h.d * w.d z ∂ρ) =
      (∫ z, divergence μ (k z) g.d * w.d z ∂ρ) + divergence μ g.d h.d := by
  have hi (a : Prior μ) :
      Integrable (Function.uncurry fun z y => delta (k z y) (a.d y)) (w.law.prod μ) :=
    (continuous_delta hk (a.cont.comp continuous_snd) (fun t => hp t.1 t.2)
      (fun t => a.pos t.2)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (a : Prior μ) : (∫ z, divergence μ (k z) a.d * w.d z ∂ρ) =
      ∫ y, ∫ z, delta (k z y) (a.d y) ∂w.law ∂μ := by
    rw [← integral_integral_swap (hi a),w.integral_law]
    exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)
  have hx : Integrable (fun y => delta (g.d y) (h.d y)) μ :=
    (continuous_delta g.cont h.cont g.pos h.pos).integrable_of_hasCompactSupport (.of_compactSpace _)
  have ht : Integrable (fun y => ∫ z, delta (k z y) (g.d y) ∂w.law) μ :=
    (hi g).integral_prod_right
  rw [he,he,divergence,← integral_add ht hx]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have hc : Continuous fun z => k z y := hk.comp (continuous_id.prodMk continuous_const)
  exact center hc (fun z => hp z y) (g.pos y) (b := h.d y)
    ((w.integral_law _).trans (hm y))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Transfer.Change

module

public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Fold
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Disintegrate
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Dual
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Tactic.Ring

/-! The conditional expectation given the environment for bounded measurable
functions. The mean of the product of the two signs of a spin is its speed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple

open Filter MeasureTheory ProbabilityTheory
open Color
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Mark (Axes)
open Local (axisP axisQ)
open Walk (speed)
open scoped InnerProductSpace ENNReal

variable {N : ℕ+} {β s : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {x : Site}
  {σ : SpinConfiguration N} {F K : SpinConfiguration N → ℝ} {A B : ℝ}

/-- The state is the law of the environment followed by the law of the signs. -/
theorem law_eq (hβ : 0 ≤ β) (h : Disintegrates β s E ν) : ν.toMeasure =
    (ν.toMeasure ⊗ₘ (signKernel hβ s (axisP E) ×ₖ signKernel hβ s (axisQ E))).map
      fun p => paint E p.2.1 p.2.2 (cover E p.1) := by
  have hm := (Walk.continuous_painting E).measurable
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hfm : Measurable fun p : SpinConfiguration N × (Site → Bool) × (Site → Bool) =>
      f (paint E p.2.1 p.2.2 (cover E p.1)) := hf.comp hm
  rw [lintegral_map hf hm, Measure.lintegral_compProd hfm, Walk.lintegral_quench hβ h hf]
  refine lintegral_congr fun σ => ?_
  rw [Kernel.prod_apply]
  exact (lintegral_prod _ (hfm.comp measurable_prodMk_left).aemeasurable).symm

/-- The disintegration for bounded measurable functions. -/
theorem integral_quench (hβ : 0 ≤ β) (h : Disintegrates β s E ν) (hF : Measurable F)
    (hA : ∀ σ, |F σ| ≤ A) : ∫ σ, F σ ∂ν.toMeasure = ∫ σ, quench β s E F σ ∂ν.toMeasure := by
  have hm := (Walk.continuous_painting E).measurable
  have hfm : Measurable fun p : SpinConfiguration N × (Site → Bool) × (Site → Bool) =>
      F (paint E p.2.1 p.2.2 (cover E p.1)) := hF.comp hm
  conv_lhs => rw [law_eq hβ h]
  rw [integral_map hm.aemeasurable hF.aestronglyMeasurable, Measure.integral_compProd
    (Integrable.of_bound hfm.aestronglyMeasurable A (.of_forall fun p => hA _))]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [Kernel.prod_apply]
  exact integral_prod _ (Integrable.of_bound (hfm.comp measurable_prodMk_left).aestronglyMeasurable
    A (.of_forall fun p => hA _))

/-- Conditioning in an integral against a bounded function of the environment. -/
theorem integral_mul_env (hβ : 0 ≤ β) (h : Disintegrates β s E ν) (hF : Measurable F)
    (hA : ∀ σ, |F σ| ≤ A) (hK : Measurable K) (hB : ∀ σ, |K σ| ≤ B)
    (hc : ∀ σ, K (cover E σ) = K σ) :
    ∫ σ, F σ * K σ ∂ν.toMeasure = ∫ σ, quench β s E F σ * K σ ∂ν.toMeasure := by
  have h1 (σ) : |F σ * K σ| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul (hA σ) (hB σ) (abs_nonneg _) ((abs_nonneg _).trans (hA σ))
  rw [integral_quench (F := fun σ => F σ * K σ) hβ h (hF.mul hK) h1]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have h2 := quench_mul β s E F K σ
  simp only [hc] at h2
  exact h2

theorem signs_paint {u : Spin N} {b : Bool} {τ : SpinConfiguration N}
    (h : ⟪u.val, (τ x).val⟫_ℝ = sign b * |⟪u.val, (σ x).val⟫_ℝ|) (h0 : ⟪u.val, (σ x).val⟫_ℝ ≠ 0) :
    Frozen.signs u τ x = b := by
  change decide (0 ≤ ⟪u.val, (τ x).val⟫_ℝ) = b
  rw [h]
  have h1 := abs_pos.mpr h0
  cases b <;> simp [sign, h1.le, h0]

theorem side_paint (hp : ⟪E.p, (σ x).val⟫_ℝ ≠ 0) (hq : ⟪E.q, (σ x).val⟫_ℝ ≠ 0)
    (ω ζ : Site → Bool) : side E x (paint E ω ζ (cover E σ)) = sign (ω x) * sign (ζ x) := by
  rw [side, signs_paint (u := axisP E) (congrFun (coordinate_p_paint E ω ζ σ) x) hp,
    signs_paint (u := axisQ E) (congrFun (coordinate_q_paint E ω ζ σ) x) hq]

/-- The conditional mean of the product of the two signs. -/
theorem quench_side (β : ℝ) (hp : ⟪E.p, (σ x).val⟫_ℝ ≠ 0) (hq : ⟪E.q, (σ x).val⟫_ℝ ≠ 0) :
    quench β 0 E (side E x) σ = speed β E x σ := by
  simp only [quench, side_paint hp hq, integral_const_mul, integral_mul_const]
  rfl

theorem speed_cover (β : ℝ) (E : Axes N) (x : Site) (σ : SpinConfiguration N) :
    speed β E x (cover E σ) = speed β E x σ := by
  rw [speed, speed, amplitude_p_cover, amplitude_q_cover]

theorem abs_speed_le (β : ℝ) (E : Axes N) (x : Site) (σ : SpinConfiguration N) :
    |speed β E x σ| ≤ 1 := by
  rw [speed, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_magnet_le_one _ _ _ _)).trans
    (abs_magnet_le_one _ _ _ _)

/-- Against functions of the environment the product of the signs is the speed. -/
theorem integral_side (hβ : 0 ≤ β) (h : Disintegrates β 0 E ν)
    (hp : ∀ᵐ σ ∂ν.toMeasure, ⟪E.p, (σ x).val⟫_ℝ ≠ 0 ∧ ⟪E.q, (σ x).val⟫_ℝ ≠ 0)
    (hK : Measurable K) (hB : ∀ σ, |K σ| ≤ B) (hc : ∀ σ, K (cover E σ) = K σ) :
    ∫ σ, side E x σ * K σ ∂ν.toMeasure = ∫ σ, speed β E x σ * K σ ∂ν.toMeasure := by
  rw [integral_mul_env hβ h (measurable_side E x) (fun σ => (abs_side E x σ).le) hK hB hc]
  refine integral_congr_ae ?_
  filter_upwards [hp] with σ hσ
  rw [quench_side β hσ.1 hσ.2]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple
end

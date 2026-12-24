module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Environment
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Disintegrate
public import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! The conditional expectation given the environment as a function of the
configuration. It is measurable and bounded, reads only the environment, takes
functions of the environment out, and sends the two coordinates to the
conditional means of the two colours, continuity/scalar-variance/field.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Filter MeasureTheory ProbabilityTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Mark (Axes)
open Local (axisP axisQ)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β s : ℝ} {E : Axes N} {x y : Site}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {F G : SpinConfiguration N → ℝ}

/-- The law of the signs as a kernel of the configuration. -/
def signKernel (hβ : 0 ≤ β) (s : ℝ) (u : Spin N) :
    Kernel (SpinConfiguration N) (Site → Bool) where
  toFun σ := (Frozen.law β s (amplitude u.val σ)).toMeasure
  measurable' := Frozen.measurable_law u hβ s

instance (hβ : 0 ≤ β) (s : ℝ) (u : Spin N) : IsMarkovKernel (signKernel (N := N) hβ s u) :=
  ⟨fun σ => (Frozen.law β s (amplitude u.val σ)).property⟩

theorem exists_bound (hF : Continuous F) : ∃ B : ℝ, ∀ σ, |F σ| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact ⟨B, fun σ => hB σ (Set.mem_univ σ)⟩

theorem continuous_painted (E : Axes N) (σ : SpinConfiguration N) : Continuous
    fun p : (Site → Bool) × (Site → Bool) => paint E p.1 p.2 (cover E σ) := by
  have h : Continuous fun p : (Site → Bool) × (Site → Bool) => (p.1, p.2, cover E σ) :=
    continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  have h2 := (continuous_paint E).comp h
  exact h2

theorem continuous_painting (E : Axes N) : Continuous
    fun p : (SpinConfiguration N × (Site → Bool)) × (Site → Bool) =>
      paint E p.1.2 p.2 (cover E p.1.1) := by
  have h : Continuous fun p : (SpinConfiguration N × (Site → Bool)) × (Site → Bool) =>
      (p.1.2, p.2, cover E p.1.1) :=
    (continuous_snd.comp continuous_fst).prodMk
      (continuous_snd.prodMk ((continuous_cover E).comp (continuous_fst.comp continuous_fst)))
  have h2 := (continuous_paint E).comp h
  exact h2

theorem measurable_quench (hβ : 0 ≤ β) (s : ℝ) (E : Axes N) (hF : Continuous F) :
    Measurable (quench β s E F) := by
  let κ : Kernel (SpinConfiguration N × (Site → Bool)) (Site → Bool) :=
    (signKernel hβ s (axisQ E)).comap Prod.fst measurable_fst
  have h1 : StronglyMeasurable fun p : (SpinConfiguration N × (Site → Bool)) × (Site → Bool) =>
      F (paint E p.1.2 p.2 (cover E p.1.1)) := (hF.comp (continuous_painting E)).stronglyMeasurable
  have h2 := h1.integral_kernel_prod_right' (κ := κ)
  exact (h2.integral_kernel_prod_right' (κ := signKernel hβ s (axisP E))).measurable

theorem abs_quench_le (β s : ℝ) (E : Axes N) {B : ℝ} (hF : ∀ σ, |F σ| ≤ B)
    (σ : SpinConfiguration N) : |quench β s E F σ| ≤ B :=
  abs_integral_law_le fun _ => abs_integral_law_le fun _ => hF _

theorem integrable_quench (hβ : 0 ≤ β) (s : ℝ) (E : Axes N) (hF : Continuous F) :
    Integrable (quench β s E F) ν.toMeasure := by
  obtain ⟨B, hB⟩ := exists_bound hF
  exact Integrable.of_bound (measurable_quench hβ s E hF).aestronglyMeasurable B
    (Eventually.of_forall (abs_quench_le β s E hB))

/-- The conditional expectation only reads the environment. -/
theorem quench_cover (β s : ℝ) (E : Axes N) (F : SpinConfiguration N → ℝ)
    (σ : SpinConfiguration N) : quench β s E F (cover E σ) = quench β s E F σ := by
  rw [quench, quench, cover_cover, amplitude_p_cover, amplitude_q_cover]

/-- A function of the environment comes out of the conditional expectation. -/
theorem quench_mul (β s : ℝ) (E : Axes N) (F G : SpinConfiguration N → ℝ)
    (σ : SpinConfiguration N) :
    quench β s E (fun τ => F τ * G (cover E τ)) σ = quench β s E F σ * G (cover E σ) := by
  simp only [quench, cover_paint, cover_cover, integral_mul_const]

theorem quench_mul_coordinates (β s : ℝ) (E : Axes N) (f g : (Site → ℝ) → ℝ)
    (σ : SpinConfiguration N) :
    quench β s E (fun τ => f (coordinate E.p τ) * g (coordinate E.q τ)) σ =
      (∫ ω, f (tinted ω (amplitude E.p σ)) ∂(Frozen.law β s (amplitude E.p σ)).toMeasure) *
        ∫ ζ, g (tinted ζ (amplitude E.q σ)) ∂(Frozen.law β s (amplitude E.q σ)).toMeasure := by
  simp only [quench, coordinate_p_paint, coordinate_q_paint, integral_const_mul, integral_mul_const]

theorem quench_p (β s : ℝ) (E : Axes N) (x : Site) (σ : SpinConfiguration N) :
    quench β s E (fun τ => coordinate E.p τ x) σ = height β s (amplitude E.p σ) x := by
  have h := quench_mul_coordinates β s E (fun ξ => ξ x) (fun _ => 1) σ
  simp only [mul_one, integral_const, probReal_univ, one_smul, tinted, integral_mul_const] at h
  exact h.trans (mul_comm _ _)

theorem quench_q (β s : ℝ) (E : Axes N) (x : Site) (σ : SpinConfiguration N) :
    quench β s E (fun τ => coordinate E.q τ x) σ = height β s (amplitude E.q σ) x := by
  have h := quench_mul_coordinates β s E (fun _ => 1) (fun ξ => ξ x) σ
  simp only [one_mul, integral_const, probReal_univ, one_smul, tinted, integral_mul_const] at h
  exact h.trans (mul_comm _ _)

theorem integral_shade (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (hG : AEStronglyMeasurable G (shade E ν).toMeasure) :
    ∫ η, G η ∂(shade E ν).toMeasure = ∫ σ, G (cover E σ) ∂ν.toMeasure :=
  integral_map (continuous_cover E).measurable.aemeasurable hG

/-- Conditioning in an integral against a continuous function of the environment. -/
theorem integral_mul_cover (h : Disintegrates β s E ν) (hF : Continuous F)
    (hG : Continuous fun σ => G (cover E σ)) :
    ∫ σ, F σ * G (cover E σ) ∂ν.toMeasure =
      ∫ σ, quench β s E F σ * G (cover E σ) ∂ν.toMeasure := by
  have hc : Continuous fun σ => F σ * G (cover E σ) := hF.mul hG
  refine (h _ hc).trans ?_
  exact integral_congr_ae (Eventually.of_forall fun σ => quench_mul β s E F G σ)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end

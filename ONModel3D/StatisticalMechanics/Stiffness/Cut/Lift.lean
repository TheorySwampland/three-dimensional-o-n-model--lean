module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Part
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Tactic.Linarith

/-! Integration over the environment and then over the signs. A function of the
spins is read at a fixed environment as a function of the two sign fields. The
law of the signs is a measurable family, and the two steps give the original
state for every phase that disintegrates over its environment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut

open Filter MeasureTheory ProbabilityTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Mark (Axes)
open Color (cover shade quench amplitude paint tint Disintegrates continuous_cover)
open scoped InnerProductSpace Topology ENNReal

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {f g : SpinConfiguration N → ℝ}

/-- A function of the spins at the environment of `η`, as a function of the signs. -/
def lift (E : Axes N) (f : SpinConfiguration N → ℝ) (η : SpinConfiguration N) (ω : Signs) : ℝ :=
  f (paint E ω.1 ω.2 (cover E η))

instance (η : SpinConfiguration N) : IsProbabilityMeasure (signLaw β E η) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.prod _ _))

theorem amplitude_cover (E : Axes N) (η : SpinConfiguration N) :
    amplitude E.p (cover E η) = amplitude E.p η ∧ amplitude E.q (cover E η) = amplitude E.q η := by
  constructor <;> funext x
  · exact (congrArg abs (E.p_join _ _ _)).trans (abs_abs _)
  · exact (congrArg abs (E.q_join _ _ _)).trans (abs_abs _)

theorem cover_cover (E : Axes N) (η : SpinConfiguration N) : cover E (cover E η) = cover E η := by
  funext x
  refine E.fold_eq_of (E.base_join _ _ _) ?_ ?_
  · exact congrFun (amplitude_cover E η).1 x
  · exact congrFun (amplitude_cover E η).2 x

theorem signLaw_cover (η : SpinConfiguration N) : signLaw β E (cover E η) = signLaw β E η := by
  rw [signLaw, signLaw, (amplitude_cover E η).1, (amplitude_cover E η).2]

theorem lift_cover (η : SpinConfiguration N) : lift E f (cover E η) = lift E f η := by
  funext ω
  rw [lift, lift, cover_cover]

theorem continuous_paint (E : Axes N) :
    Continuous fun x : SpinConfiguration N × Signs => paint E x.2.1 x.2.2 x.1 := by
  refine continuous_pi fun x => ?_
  have hv : Continuous fun z : SpinConfiguration N × Signs => (z.1 x).val :=
    continuous_subtypeVal.comp ((continuous_apply x).comp continuous_fst)
  have h1 : Continuous fun z : SpinConfiguration N × Signs => sign (z.2.1 x) :=
    (Frozen.continuous_sign x).comp (continuous_fst.comp continuous_snd)
  have h2 : Continuous fun z : SpinConfiguration N × Signs => sign (z.2.2 x) :=
    (Frozen.continuous_sign x).comp (continuous_snd.comp continuous_snd)
  refine Continuous.subtype_mk ?_ _
  exact ((E.continuous_base.comp hv).add ((h1.mul (continuous_const.inner (𝕜 := ℝ) hv)).smul
    continuous_const)).add ((h2.mul (continuous_const.inner (𝕜 := ℝ) hv)).smul continuous_const)

theorem continuous_lift (hf : Continuous f) :
    Continuous fun x : SpinConfiguration N × Signs => lift E f x.1 x.2 := by
  have h1 : Continuous fun x : SpinConfiguration N × Signs => (cover E x.1, x.2) :=
    ((continuous_cover E).comp continuous_fst).prodMk continuous_snd
  have h2 := (continuous_paint E).comp h1
  exact hf.comp h2

theorem continuous_lift_right (hf : Continuous f) (η : SpinConfiguration N) :
    Continuous (lift E f η) := by
  have h1 : Continuous fun ω : Signs => (η, ω) := continuous_const.prodMk continuous_id
  have h2 := (continuous_lift (E := E) hf).comp h1
  exact h2

theorem integrable_signs {h : Signs → ℝ} (hh : Continuous h) (η : SpinConfiguration N) :
    Integrable h (signLaw β E η) :=
  hh.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem amplitude_mem {p : SpinSpace N} (hp : ‖p‖ = 1) (σ : SpinConfiguration N) (x : Site) :
    amplitude p σ x ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨abs_nonneg _, (abs_real_inner_le_norm _ _).trans ?_⟩
  rw [hp, one_mul, norm_eq_of_mem_sphere]

theorem measurable_amplitude (p : SpinSpace N) (x : Site) :
    Measurable fun σ : SpinConfiguration N => amplitude p σ x :=
  (continuous_const.inner (𝕜 := ℝ) (continuous_subtypeVal.comp (continuous_apply x))).abs.measurable

/-- The signs of one colour as a measurable family. -/
def colourKernel (hβ : 0 ≤ β) {p : SpinSpace N} (hp : ‖p‖ = 1) :
    Kernel (SpinConfiguration N) (Site → Bool) :=
  ⟨fun σ => (Frozen.law β 0 (amplitude p σ)).toMeasure, Frozen.measurable_state
    (fun σ => Frozen.bond_nonneg hβ fun x => (amplitude_mem hp σ x).1)
    (fun _ => ((measurable_amplitude p _).mul (measurable_amplitude p _)).const_mul _)
    fun x => (measurable_amplitude p x).const_mul _⟩

instance (hβ : 0 ≤ β) {p : SpinSpace N} (hp : ‖p‖ = 1) : IsMarkovKernel (colourKernel hβ hp) :=
  ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (ProbabilityMeasure.toMeasure _))⟩

theorem signLaw_eq (hβ : 0 ≤ β) (η : SpinConfiguration N) : signLaw β E η =
    (colourKernel hβ E.norm_p ×ₖ colourKernel hβ E.norm_q) η := by
  rw [Kernel.prod_apply]
  rfl

/-- Means over the signs are measurable in the environment. -/
theorem measurable_integral_signs (hβ : 0 ≤ β) {G : SpinConfiguration N × Signs → ℝ}
    (hG : Measurable G) : Measurable fun η => ∫ ω, G (η, ω) ∂signLaw β E η := by
  simp only [signLaw_eq hβ]
  exact (hG.stronglyMeasurable.integral_kernel_prod_right').measurable

theorem quench_eq (hf : Continuous f) (σ : SpinConfiguration N) :
    quench β 0 E f σ = ∫ ω, lift E f σ ω ∂signLaw β E σ :=
  (integral_prod _ (integrable_signs (continuous_lift_right hf σ) σ)).symm

theorem quench_cover (hf : Continuous f) (σ : SpinConfiguration N) :
    quench β 0 E f (cover E σ) = quench β 0 E f σ := by
  rw [quench_eq hf, quench_eq hf, signLaw_cover, lift_cover]

theorem measurable_quench (hβ : 0 ≤ β) (hf : Continuous f) : Measurable (quench β 0 E f) := by
  simp only [funext (quench_eq (β := β) (E := E) hf)]
  exact measurable_integral_signs hβ (continuous_lift hf).measurable

theorem integral_shade {G : SpinConfiguration N → ℝ} (hG : Measurable G) :
    ∫ η, G η ∂(shade E ν).toMeasure = ∫ σ, G (cover E σ) ∂ν.toMeasure :=
  integral_map (continuous_cover E).measurable.aemeasurable hG.aestronglyMeasurable

/-- The state is the law of the environment followed by the law of the signs. -/
theorem integral_disintegrate (hβ : 0 ≤ β) (hd : Disintegrates β 0 E ν) (hf : Continuous f) :
    ∫ η, ∫ ω, lift E f η ω ∂signLaw β E η ∂(shade E ν).toMeasure = ∫ σ, f σ ∂ν.toMeasure := by
  rw [integral_shade (measurable_integral_signs hβ (continuous_lift hf).measurable), hd f hf]
  simp only [quench_eq hf, signLaw_cover, lift_cover]

/-- A function reads the signs of the sites on which it depends. -/
theorem readsSigns_lift {B : Finset Site} (hf : DependsOn f (B : Set Site))
    (η : SpinConfiguration N) : ReadsSigns (lift E f η) B := fun ω ζ h => hf fun x hx => by
  simp only [paint, (h x hx).1, (h x hx).2]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut
end

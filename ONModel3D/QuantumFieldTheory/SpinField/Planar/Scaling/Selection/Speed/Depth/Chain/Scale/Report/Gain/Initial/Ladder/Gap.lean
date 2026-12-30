module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Change.Reveal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Test
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The free law given the spins of the pinned cells. A sample keeps
these spins, and drawing the open cells again leaves the law fixed. The
total variation of two laws is reached by one test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian
open LayerBridge.Exterior (read continuous_read)
open LayerBridge.Surface (Updates)
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Posterior
open Stress.Fixed.Gap.Report (Test)
open Block (tile region ball center width baseline referencePrior reference pinned localGap pinsets)
open Recovery.Letter.Change (free weight_test)
open scoped ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

local instance : Nonempty Ω := ⟨exterior 0⟩

/-- The total variation is reached by a test of size one. -/
theorem variation_le {E : Type} [MeasurableSpace E] [MeasurableSpace.CountablyGenerated E]
    {P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {K : ℝ}
    (h : ∀ f : E → ℝ, Test f 1 → (∫ x, f x ∂P) - ∫ x, f x ∂Q ≤ K) : tvDist P Q ≤ K := by
  let κ := Kernel.const Unit P
  let η := Kernel.const Unit Q
  have : IsMarkovKernel κ := by unfold κ; infer_instance
  have : IsMarkovKernel η := by unfold η; infer_instance
  have he : tvDist P Q = (∫ x, Mesh.Height.Variation.sign κ η () x ∂P) -
      ∫ x, Mesh.Height.Variation.sign κ η () x ∂Q := Mesh.Height.Variation.sign_eq κ η ()
  rw [he]
  exact h _ ((Mesh.Height.Variation.sign_test κ η).comp measurable_prodMk_left)

variable (c : Site) (L : ℕ) (v : Site) (J : Finset Site)

theorem disintegrate :
    baseline c L v J ∘ₘ (free c L v).toMeasure.map (read (region c L J)) = (free c L v).toMeasure :=
  (condDistrib_comp_map (continuous_read _).measurable.aemeasurable measurable_id.aemeasurable).trans
    Measure.map_id

private theorem joint_eq :
    (free c L v).toMeasure.map (read (region c L J)) ⊗ₘ baseline c L v J =
      (free c L v).toMeasure.map fun σ => (read (region c L J) σ,σ) :=
  compProd_map_condDistrib (continuous_read _).measurable.aemeasurable measurable_id.aemeasurable

instance marginal_probability :
    IsProbabilityMeasure ((free c L v).toMeasure.map (read (region c L J))) :=
  (Measure.isProbabilityMeasure_map_iff (continuous_read _).measurable.aemeasurable).mpr inferInstance

/-- Given the spins of the pinned cells, a sample has these spins. -/
theorem prior_fixed : ∀ᵐ e ∂(free c L v).toMeasure.map (read (region c L J)),
    ∀ᵐ σ ∂baseline c L v J e, read (region c L J) σ = e := by
  have hx : Measurable (read (N := 2) (region c L J)) := (continuous_read _).measurable
  refine Measure.ae_ae_of_ae_compProd (p := fun p => read (region c L J) p.2 = p.1) ?_
  rw [joint_eq]
  exact (ae_map_iff (hx.prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun (hx.comp measurable_snd) measurable_fst)).mpr (.of_forall fun _ => rfl)

private theorem update_read (σ : Ω) :
    ∀ᵐ τ ∂specification 2 betaChi (ball c L v 3 \ region c L J) σ,
      read (region c L J) τ = read (region c L J) σ := by
  change ∀ᵐ τ ∂(updateLaw betaChi (ball c L v 3 \ region c L J) σ).toMeasure, _
  let D := ball c L v 3 \ region c L J
  have hc : Continuous (fillRegion D σ) := continuous_fill D σ
  have hp : ∀ᵐ τ ∂(updateLaw betaChi D σ).toMeasure, τ ∈ Set.range (fillRegion D σ) := by
    rw [updateLaw,volumeLaw,ProbabilityMeasure.toMeasure_map]
    exact ae_map_mem_range (isCompact_range hc).measurableSet hc.measurable.aemeasurable
  filter_upwards [hp] with τ hτ
  obtain ⟨η,rfl⟩ := hτ
  funext x
  have hx : x.val ∉ D := fun h => (Finset.mem_sdiff.mp h).2 x.property
  simp [LayerBridge.Exterior.read,fillRegion,hx]

/-- The conditional free law keeps its Gibbs property off the pinned cells. -/
theorem prior_updates : ∀ᵐ e ∂(free c L v).toMeasure.map (read (region c L J)),
    specification 2 betaChi (ball c L v 3 \ region c L J) ∘ₘ baseline c L v J e =
      baseline c L v J e := by
  let X := read (N := 2) (region c L J)
  let μ := (free c L v).toMeasure
  let K := baseline c L v J
  let T := specification 2 betaChi (ball c L v 3 \ region c L J)
  have hx : Measurable X := (continuous_read _).measurable
  have hu : T ∘ₘ μ = μ := Pulse.free_updates c L v J
  have hj : μ.map X ⊗ₘ (T ∘ₖ K) = μ.map fun σ => (X σ,σ) := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have hg : Measurable fun p : Pattern 2 (region c L J) × Ω => ∫⁻ τ, f (p.1,τ) ∂T p.2 :=
      Measurable.lintegral_kernel_prod_right' (κ := T.comap Prod.snd measurable_snd)
        (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    have h₁ : (∫⁻ p, f p ∂μ.map X ⊗ₘ (T ∘ₖ K)) =
        ∫⁻ p, (∫⁻ τ, f (p.1,τ) ∂T p.2) ∂μ.map X ⊗ₘ K := by
      rw [Measure.lintegral_compProd hf,Measure.lintegral_compProd hg]
      exact lintegral_congr fun e => Kernel.lintegral_comp _ _ _ (hf.comp measurable_prodMk_left)
    have hm : Measurable fun σ : Ω => (X σ,σ) := hx.prodMk measurable_id
    have h₀ : μ.map X ⊗ₘ K = μ.map fun σ => (X σ,σ) := joint_eq c L v J
    rw [h₁,h₀,lintegral_map hg hm,lintegral_map hf hm]
    have h₂ : (∫⁻ σ, f (X σ,σ) ∂μ) = ∫⁻ σ, ∫⁻ τ, f (X τ,τ) ∂T σ ∂μ := by
      nth_rewrite 1 [← hu]
      exact Measure.lintegral_bind T.aemeasurable (hf.comp hm).aemeasurable
    rw [h₂]
    refine lintegral_congr fun σ => lintegral_congr_ae ?_
    filter_upwards [update_read c L v J σ] with τ hτ
    rw [show X τ = X σ from hτ]
  have h := condDistrib_ae_eq_of_measure_eq_compProd hx.aemeasurable measurable_id.aemeasurable hj.symm
  filter_upwards [h] with e he
  exact (Kernel.comp_apply T K e).symm.trans he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

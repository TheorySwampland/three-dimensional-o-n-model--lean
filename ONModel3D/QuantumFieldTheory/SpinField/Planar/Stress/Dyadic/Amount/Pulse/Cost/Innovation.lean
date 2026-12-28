module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Prior

/-! Innovation for point tables under the conditional free-volume law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost

open MeasureTheory Filter ProbabilityTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open NonGaussian.Bridge.Prediction (coord continuous_splice coord_cont)
open Scaling.Equator.Window.Bridge
open Posterior.Precision

open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites mem_observedSites)
open scoped ProbabilityTheory

variable {β : ℝ} (hβ : 0 ≤ β) (Λ S : Finset Site) (σ₀ : SpinConfiguration 2)

local notation "G" => freeGraph hβ Λ
local notation "D" => observedSites Λ S
local notation "P" => ProbabilityMeasure.toMeasure (volumeLaw β Λ 0 σ₀)

attribute [local instance] hasSpin

def prior (z : Pattern 2 S) : ProbabilityMeasure (SpinConfiguration 2) :=
  ⟨condDistrib id (read S) P z, inferInstance⟩

theorem measurable_prior : Measurable fun z => (prior (β := β) Λ S σ₀ z).toMeasure :=
  (condDistrib id (read S) P).measurable

theorem integral_prior {F : ProbabilityMeasure (SpinConfiguration 2) → ℝ}
    (hf : Measurable fun z => F (prior (β := β) Λ S σ₀ z)) :
    (∫ z, F (prior (β := β) Λ S σ₀ z) ∂(P).map (read S)) =
      ∫ ξ, F (given hβ Λ S σ₀ ξ) ∂(pins G D).toMeasure := by
  have he := conditional hβ Λ S σ₀
  rw [pin_marginal hβ Λ S σ₀] at he ⊢
  rw [integral_map_of_stronglyMeasurable (project_cont Λ S σ₀).measurable hf.stronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [ae_of_ae_map (project_cont Λ S σ₀).measurable.aemeasurable he] with ξ hξ
  exact congrArg F (Subtype.ext (hξ.trans (pinKernel_project hβ Λ S σ₀ ξ)))

variable {K : Type} [Fintype K] (x : K → ↥Λ) (b : K → ℝ) (m : K → Bool)

variable {Λ} in
def wires (x : K → ↥Λ) (b : K → ℝ) (u : K × Fin 2) (σ : SpinConfiguration 2) : ℝ :=
  b u.1 * coord u.2 (x u.1).val σ

omit [Fintype K] in
theorem wires_cont (u : K × Fin 2) : Continuous (wires x b u) :=
  continuous_const.mul (coord_cont _ _)

theorem change_given (i : Fin 2) (a : ↥Λ) (ξ : Pattern 2 Λ) :
    change (given hβ Λ S σ₀ ξ) (wires x b) (coord i a.val) m =
      change (hidden G D ξ) ((Channel.paired x b).scalar D ξ) (spin D ξ i a) m := by
  rw [given, change_map _ (complete_measurable Λ S σ₀ ξ)
    (fun u => (wires_cont Λ x b u).measurable) (coord_cont i a.val).measurable]
  have hw : (fun u => wires x b u ∘ complete Λ S σ₀ ξ) =
      (Channel.paired x b).scalar D ξ := by
    funext u η
    simp [wires, complete, coord, fillRegion, Channel.scalar, Channel.input, Channel.signal,
      Channel.paired]
  have ht : coord i a.val ∘ complete Λ S σ₀ ξ = spin D ξ i a := by
    funext η
    simp [complete, coord, fillRegion, spin]
  rw [hw, ht]

/-- No distinctness of the (x_k) is required.  The covariance moments already
average over both pinned spins and actual reports at the interpolated precision. -/
theorem innovation (i : Fin 2) (a : ↥Λ) :
    (∫ z, change (prior (β := β) Λ S σ₀ z) (wires x b) (coord i a.val) m
      ∂(P).map (read S)) = ∫ t in (0 : ℝ)..1, fee G D x b m i a t := by
  rw [integral_prior hβ Λ S σ₀ (F := fun μ => change μ (wires x b) (coord i a.val) m)
    (measurable_change _ (measurable_prior Λ S σ₀) (fun u => (wires_cont Λ x b u).measurable)
      (coord_cont _ _).measurable m), ← average_change G D x b m i a]
  exact integral_congr_ae (.of_forall (change_given hβ Λ S σ₀ x b m i a))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost
end

module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Control
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Common

/-! Uniform two-sided entropy tests for arbitrary observed sites. First pass
to the stationary state and then randomize the common exterior angle,
os/vector/patch.md, lines 7–18, 49–56, and os/vector/bridge.md, lines 85–95. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Amplitude (alignedUpdate)
variable {N : ℕ+} {i j : Fin N} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem aligned_entropy (hij : i ≠ j) (hβ : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ∀ {B D : Finset Site}, (∀ x ∈ B, cell w x ⊆ D) →
      TestBound B μ (alignedUpdate hij β D μ) (ε * B.card) ∧
      TestBound B (alignedUpdate hij β D μ) μ (ε * B.card) := by
  have hp : 0 < 12 * |β| := by positivity
  have he := eventually_close hij hβ hm ht hg (div_pos hε hp)
  have hr := retains hij hβ hm ht hg
  filter_upwards [he] with w hw
  intro B D hd
  have g : B ⊆ D := fun x hx => hd x hx (self_mem_cell w x)
  have hu : 12 * |β| * (ε / (12 * |β|) * B.card) = ε * B.card := by
    rw [← mul_assoc,mul_div_cancel₀ _ hp.ne']
  constructor
  · apply TestBound.transfer_left hr
    filter_upwards [eventually_ge_atTop D] with Λ hΛ
    exact ((hw g hΛ hd).symm.testBound hij hβ).mono hu.le
  · apply TestBound.transfer_right hr
    filter_upwards [eventually_ge_atTop D] with Λ hΛ
    exact ((hw g hΛ hd).testBound hij hβ).mono hu.le

/-- Use a uniform common direction on all exterior neighbors. Both
directions use the same error, for all finite sets with the given padding. -/
theorem common_entropy (hij : i ≠ j) (hβ : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ∀ {B D : Finset Site}, (∀ x ∈ B, cell w x ⊆ D) →
      TestBound B μ (common hij (alignedUpdate hij β D μ)) (ε * B.card) ∧
      TestBound B (common hij (alignedUpdate hij β D μ)) μ (ε * B.card) := by
  have ho := (Replacement.Controlled.of_stationary ht hg).isotropic hβ hm
  filter_upwards [aligned_entropy hij hβ hm ht hg hε] with w hw
  intro B D hd
  exact ⟨(hw hd).1.common_right hij ho,(hw hd).2.common_left hij ho⟩

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end

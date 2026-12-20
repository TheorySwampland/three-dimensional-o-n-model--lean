module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Removal
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Comparison

/-! Apply the same trimmed test in two nested volumes. The estimate holds
for an arbitrary continuous test family in the environment, os/vector/patch.md,
lines 49–54. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Amplitude (read direction profile)
open AxialComparison (otherBlock)
open Sign (Assignment)
open scoped unitInterval

variable {D T Λ B A : Finset Site} {β : ℝ} {ρ : Site → ℝ}
open Activation (pr continuous_pr Record)
open Amplitude (length_nonneg length_le continuous_length)
variable {N : ℕ+} {i j : Fin N} {μ : ProbabilityMeasure (SpinConfiguration N)}
  {l h w s : ℕ}

theorem integral_triangle {X : Type*} [MeasurableSpace X] {m : Measure X}
    {a b c d : X → ℝ} (ha : Integrable a m) (hb : Integrable b m)
    (hc : Integrable c m) (hd : Integrable d m) {r p q : ℝ}
    (h₁ : (∫ x, |a x - b x| ∂m) ≤ r) (h₂ : (∫ x, |b x - c x| ∂m) ≤ p)
    (h₃ : (∫ x, |d x - c x| ∂m) ≤ q) : (∫ x, |a x - d x| ∂m) ≤ r + p + q := by
  have hi := (ha.sub hb).abs
  have hj := (hb.sub hc).abs
  have hk := (hd.sub hc).abs
  refine (integral_mono (ha.sub hd).abs ((hi.add hj).add hk) ?_).trans ?_
  · exact fun x => (abs_sub_le _ (c x) _).trans (add_le_add
      (abs_sub_le _ (b x) _) (abs_sub_comm _ _).le)
  · rw [integral_add' (hi.add hj) hk, integral_add' hi hj]
    exact add_le_add (add_le_add h₁ h₂) h₃

namespace Cover
variable (C : Cover l h B)

theorem assembled {hij : i ≠ j} (gB : B ⊆ D) (g : C.region ⊆ D)
    (e : D ⊆ Λ) (hβ : 0 ≤ β) (ht : IsTranslationInvariant μ)
    (hr : Hidden.Retains hij β μ μ) (hs : ∀ y ∈ C.region, cell s y ⊆ D) :
    Close i j β μ gB (gB.trans e)
      (2 * ((B \ C.K).card : ℝ) + 2 * (B.card * expense i j β μ h s) +
        C.region.card * (factor β l * delta i j β μ s) +
        (2 * ((B \ C.K).card : ℝ) + 2 * (B.card * expense i j β μ h s))) := by
  intro F hf hF
  have ha {W : Finset Site} (a : B ⊆ W) : Integrable (fun ξ =>
      alignedMean β W (Amplitude.length (pr i j ξ)) (pull a (F (pr i j ξ)))) μ.toMeasure :=
    ((continuous_alignedMean_param β W (continuous_length i j) ((continuous_pull a).comp hf)).comp
      (continuous_pr i j)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hb := C.continuous_freeTest β hf
  refine integral_triangle (ha gB) (integrable_reading g β μ hb)
    (integrable_reading (g.trans e) β μ hb) (ha (gB.trans e))
    (C.removal gB g hβ ht hr hs hf hF) ?_
    (C.removal (gB.trans e) (g.trans e) hβ ht hr (fun y hy => (hs y hy).trans e) hf hF)
  exact reading_diff g e hβ ht hs (factor_nonneg β l) hb
    fun U => C.sensitivity β (length_nonneg U) (length_le U) ((hF U).trim C.sub C.kept)

end Cover

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end

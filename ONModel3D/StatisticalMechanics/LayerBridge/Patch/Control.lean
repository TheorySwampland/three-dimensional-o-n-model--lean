module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Assembly
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Limit
import Mathlib.Tactic.Linarith

/-! Take the cell size large once, and only then choose the uniform padding
for every finite observation set, os/vector/patch.md, lines 49–56. -/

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

def errorFactor (β : ℝ) (l : ℕ) : ℝ :=
  4 * volume (Nat.sqrt l) * (24 * |β|) + volume l * factor β l

theorem Cover.loss_le (C : Cover l h B) :
    ((B \ C.K).card : ℝ) ≤ (3 * (2 * (h : ℝ) + 1) / (2 * (l : ℝ) + 2)) * B.card := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast C.loss

theorem Cover.bound (C : Cover l (Nat.sqrt l) B) {hij : i ≠ j}
    (gB : B ⊆ D) (e : D ⊆ Λ) (hβ : 0 ≤ β) (ht : IsTranslationInvariant μ)
    (hr : Hidden.Retains hij β μ μ) (hd : ∀ x ∈ B, cell w x ⊆ D) (hw : 2*l ≤ w) :
    Close i j β μ gB (gB.trans e)
      ((4 * (3 * (2 * (Nat.sqrt l : ℝ) + 1) / (2 * (l : ℝ) + 2) + eta i j β μ (Nat.sqrt l)) +
        errorFactor β l * delta i j β μ (w-2*l)) * B.card) := by
  have hu := C.assembled gB (C.region_subset hd hw) e hβ ht hr (C.deep hd hw)
  refine hu.mono ?_
  have hc : (C.region.card : ℝ) ≤ volume l * (B.card : ℝ) := by
    unfold volume
    exact_mod_cast C.card_region
  have ha := mul_le_mul_of_nonneg_right hc (mul_nonneg (factor_nonneg β l)
    (delta_nonneg i j β μ (w-2*l)))
  have hb := C.loss_le
  unfold expense errorFactor
  linarith only [ha,hb]

theorem eventually_close (hij : i ≠ j) (hβ : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ∀ {B D Λ : Finset Site} (g : B ⊆ D) (e : D ⊆ Λ),
      (∀ x ∈ B, cell w x ⊆ D) → Close i j β μ g (g.trans e) (ε * B.card) := by
  obtain ⟨l,_,hl⟩ := patch_limit (A := 4) (C := errorFactor β) (tendsto_delta i j hβ.le μ)
    (tendsto_eta i j hβ hm ht hg) hε
  have hr := retains hij hβ hm ht hg
  filter_upwards [hl] with w hw
  intro B D Λ g e hd
  obtain ⟨C⟩ := exists_cover B (Nat.sqrt_le_self l)
  exact (C.bound g e hβ.le ht hr hd (by omega)).mono
    (mul_le_mul_of_nonneg_right hw.2 (Nat.cast_nonneg _))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end

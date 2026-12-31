module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Formula
import Mathlib.Tactic.Linarith

/-! Grid changes affect the increment only through the readings clipped to the same window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

open Set Metric
open Refined.Cell (tile index Resolves algebra envelope sheets index_mono index_inter index_sdiff)
open Refined.Refinement (live mem_live live_algebra Ignores)
open Refined.Reading (Mesh value)
open UniqueCFT.Entropy.PulseWord.Algebra (chargeAt mutualInfo)
open Corner.Mix (reading)
open scoped ENNReal

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {F E W V : Set ℂ} {κ a s : ℝ} {f : Finset (Finset ι) → ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}

local notation "𝓒" => envelope κ
local notation "𝓘" => index 𝓒 D
local notation "𝓐" => algebra M 𝓒 D


def difference (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (V W F E : Set ℂ) :=
  (offset M x Ω V W F E - offset M x Ω V W (W ∩ F) (W ∩ E)) / 2

theorem localize (m : Mesh M x Ω κ a D f) (hf : Ignores (live 𝓒 D) f)
    (d : Resolves 𝓒 D F) (e : Resolves 𝓒 D E) (w : Resolves 𝓒 D W)
    (he : F ⊆ E) (hw : E \ F ⊆ W) (hg : Away W F E a) :
    let u := Reading.value M x Ω κ a D f
    u E - u F = u (W ∩ E) - u (W ∩ F) + difference M x Ω 𝓒 W F E := by
  have h₁ := formula m hf d e w he hw hg
  have hv (A : Set ℂ) : W \ closure (W ∩ A) = W \ closure A := by
    ext z
    simp only [mem_sdiff]
    exact and_congr_right fun hz => not_congr
      ⟨fun h => closure_mono inter_subset_right h,fun h =>
        w.opened.inter_closure ⟨hz,h⟩⟩
  have h₂ := formula m hf (w.inter d) (w.inter e) w
    (fun _ h => ⟨h.1,he h.2⟩) (fun _ h => h.1.1)
    (fun z hz v h => hg z hz v ⟨h.1.2,fun hv => h.2 (w.opened.inter_closure ⟨h.1.1,hv⟩)⟩)
  have hj : localPart κ a D f W (W ∩ F) (W ∩ E) = localPart κ a D f W F E := by
    simp only [localPart,← inter_assoc,inter_self,hv]
  rw [hj] at h₂
  dsimp only [difference]
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end

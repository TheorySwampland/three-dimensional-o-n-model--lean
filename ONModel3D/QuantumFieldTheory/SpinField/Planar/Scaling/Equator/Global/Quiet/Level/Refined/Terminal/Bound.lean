module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Coarse
import Mathlib.Tactic.Linarith

/-! Only four clipped readings are needed to estimate the contribution at the coarsest scale. -/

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

open Refined.Section (Bound Radials)
open Refined.Boundary (factor)

variable {u : ℂ} {b : ℝ}

def Four (W F E : Set ℂ) (P : Set ℂ → Prop) :=
  P (W ∩ F) ∧ P (W ∩ E) ∧ P (W \ closure F) ∧ P (W \ closure E)

theorem local_bound (m : Mesh M x Ω κ a D f) (hd : Resolves 𝓒 D F)
    (he : Resolves 𝓒 D E) (hw : Resolves 𝓒 D W)
    (hr : Radials 𝓒 D a) (hi : W ⊆ closedBall u (20*a)) (hb : 0 ≤ b)
    (hc : Four W F E (fun U => Bound M x Ω 𝓒 U (2*a) a b)) :
    |localPart κ a D f W F E| ≤ 4 * factor 40 * b := by
  have h₁ := coarse m (hw.inter hd) hr (inter_subset_left.trans hi) hb hc.1
  have h₂ := coarse m (hw.inter he) hr (inter_subset_left.trans hi) hb hc.2.1
  have h₃ := coarse m (hw.sdiff hd) hr (sdiff_subset.trans hi) hb hc.2.2.1
  have h₄ := coarse m (hw.sdiff he) hr (sdiff_subset.trans hi) hb hc.2.2.2
  unfold localPart
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃,abs_le.mp h₄]

theorem coarse_bound (m : Mesh M x Ω κ a D f) (hf : Ignores (live 𝓒 D) f)
    (d : Resolves 𝓒 D F) (e : Resolves 𝓒 D E) (w : Resolves 𝓒 D W)
    (he : F ⊆ E) (hw : E \ F ⊆ W) (hg : Away W F E a)
    (hr : Radials 𝓒 D a) (hi : W ⊆ closedBall u (20*a)) (hb : 0 ≤ b)
    (hc : Four W F E (fun U => Bound M x Ω 𝓒 U (2*a) a b)) :
    |2 * (Reading.value M x Ω κ a D f E - Reading.value M x Ω κ a D f F) - offset M x Ω 𝓒 W F E|
      ≤ 4 * factor 40 * b := by
  rw [formula m hf d e w he hw hg,add_sub_cancel_right]
  exact local_bound m d e w hr hi hb hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Ledger.Lag
import Mathlib.Tactic.Linarith

/-! Charge both relative entropy increments in a fixed physical window to the same radial shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Ledger

open Set Metric
open UniqueCFT.Entropy.Pulse (planeNet planeNet_monotone)
open UniqueCFT.Modular.Inclusion (Ground)
open Corner.Mix (reading reading_nonneg reading_mono Admissible)
open Latitude (widths)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {n : ℕ} {θ C h K δ : ℝ}
    {F E : ℝ → Set ℂ} {W A B : Set ℂ}

local notation "𝓜" => planeNet G.net

def amount (G : Ground H) (x : H) (A : Set ℂ) :=
  Corner.Mix.reading (planeNet G.net A) x G.vacuum

def reserve (G : Ground H) (x : H) := amount G x (ball 0 10)

def balance (G : Ground H) (x : H) (W A : Set ℂ) :=
  amount G x (W ∩ A) + (reserve G x - amount G x (W \ closure A))

structure Bank (G : Ground H) (x : H) : Prop where
  unit : ‖G.vacuum‖ = 1
  disk : Admissible (planeNet G.net (ball 0 10)) x G.vacuum

namespace Bank

variable (b : Bank G x)
include b

theorem positive (A : Set ℂ) : 0 ≤ amount G x A := reading_nonneg _ _ b.unit

theorem enough : 0 ≤ reserve G x := b.positive _

theorem subset (hb : B ⊆ ball 0 10) (hi : A ⊆ B) :
    amount G x A ≤ amount G x B :=
  reading_mono (b.disk.mono b.unit (planeNet_monotone _ hb)) b.unit (planeNet_monotone _ hi)

theorem maximum (ha : A ⊆ ball 0 10) : amount G x A ≤ reserve G x :=
  b.subset Subset.rfl ha

theorem range (hw : W ⊆ ball 0 10) (A : Set ℂ) :
    balance G x W A ∈ Icc 0 (2*reserve G x) := by
  have he := b.maximum ((show W ∩ A ⊆ W from inter_subset_left).trans hw)
  have hf := b.maximum ((show W \ closure A ⊆ W from sdiff_subset).trans hw)
  exact ⟨add_nonneg (b.positive _) (sub_nonneg.mpr hf),by
    unfold balance
    linarith only [he,b.positive (W \ closure A)]⟩

theorem parts (hw : W ⊆ ball 0 10) (hi : A ⊆ B) :
    amount G x (W ∩ A) ≤ amount G x (W ∩ B) ∧
    amount G x (W \ closure B) ≤ amount G x (W \ closure A) :=
  ⟨b.subset (inter_subset_left.trans hw) (inter_subset_inter_right _ hi),
    b.subset (sdiff_subset.trans hw) fun _ hz => ⟨hz.1,fun h => hz.2 (closure_mono hi h)⟩⟩

theorem ledger (hw : W ⊆ ball 0 10) (hm : Motion n C θ h F E) (hd : 0 < C*h^2) :
    ∃ g : ℝ → ℝ, Monotone g ∧ (∀ t, g t ∈ Icc 0 (2*reserve G x)) ∧
      ∀ r ∈ widths, balance G x W (view θ r (E r)) - balance G x W (view θ r (F r)) ≤
        g (r + 2*(C*h^2)) - g r := by
  apply lag hd (mul_nonneg (by norm_num) b.enough)
    (fun _ _ => (b.range hw _).1) (fun _ _ => (b.range hw _).2)
  intro r hr s hs hrs
  obtain ⟨h₁,h₂⟩ := b.parts hw (hm.later r hr s hs hrs)
  exact add_le_add h₁ (sub_le_sub_left h₂ _)

end Bank

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Ledger
end

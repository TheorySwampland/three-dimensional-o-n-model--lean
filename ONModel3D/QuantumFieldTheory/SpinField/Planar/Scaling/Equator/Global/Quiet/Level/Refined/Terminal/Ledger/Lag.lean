module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Value
import Mathlib.Tactic.Linarith

/-! One monotone majorant records every delayed increase without a measurability assumption. -/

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

theorem lag {I : Set ℝ} {a b : ℝ → ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (ha : ∀ r ∈ I, 0 ≤ a r) (hb : ∀ r ∈ I, b r ≤ K)
    (hl : ∀ r ∈ I, ∀ s ∈ I, r + δ < s → b r ≤ a s) :
    ∃ g : ℝ → ℝ, Monotone g ∧ (∀ t, g t ∈ Icc (0:ℝ) K) ∧
      ∀ r ∈ I, b r - a r ≤ g (r + 2*δ) - g r := by
  let S (t : ℝ) : Set ℝ := {y | y = 0 ∨ ∃ r ∈ I, r + δ < t ∧ y = b r}
  have h0 (t : ℝ) : (0:ℝ) ∈ S t := .inl rfl
  have h1 (t : ℝ) : K ∈ upperBounds (S t) := by
    rintro _ (rfl|⟨r,hr,_,rfl⟩)
    · exact hK
    exact hb r hr
  have h2 (t : ℝ) : BddAbove (S t) := ⟨K,h1 t⟩
  refine ⟨fun t => sSup (S t),?_,fun t =>
    ⟨le_csSup (h2 t) (h0 t),csSup_le ⟨0,h0 t⟩ (h1 t)⟩,?_⟩
  · intro t u htu
    apply csSup_le ⟨0,h0 t⟩
    rintro y hy
    apply le_csSup (h2 u)
    rcases hy with hy | ⟨r,hr,hi,he⟩
    · exact .inl hy
    exact .inr ⟨r,hr,hi.trans_le htu,he⟩
  intro r hr
  apply sub_le_sub
  · exact le_csSup (h2 _) (.inr ⟨r,hr,by linarith only [hδ],rfl⟩)
  apply csSup_le ⟨0,h0 r⟩
  rintro _ (rfl|⟨s,hs,hi,rfl⟩)
  · exact ha r hr
  exact hl s hs r hr hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Ledger
end

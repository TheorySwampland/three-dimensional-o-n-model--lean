module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Pull
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! In a region with positive exterior signs every mean sign is positive if the
amplitudes in the region and at its neighbours are positive. A straight walk
leaves the region, and each step costs the two-point function of a bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Directional (adjacent)
open Local (single)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {β : ℝ} {a : Site → ℝ} {Λ : Finset Site} {y z : Site}

/-- A neighbour of a site of the region is one of its sites or neighbours. -/
theorem neighbour_mem (hz : z ∈ Λ) (h : y ∈ adjacent z) : y ∈ neighborhood Λ := by
  obtain ⟨f, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := Directional.mem_adjacent_iff.mp h
  · exact h2 ▸ (endpoints_mem (mem_incident.mpr (.inl (h1 ▸ hz)))).2
  · exact h1 ▸ (endpoints_mem (mem_incident.mpr (.inr (h2 ▸ hz)))).1

/-- One step of the walk. -/
theorem mean_step (hβ : 0 ≤ β) (ha : ∀ z, 0 ≤ a z) (h : y ∈ adjacent z) (hz : z ∈ Λ) :
    Real.tanh (β * (a z * a y)) * ∫ ω, sign (ω y) ∂(single β 0 (some Λ) a).toMeasure ≤
      ∫ ω, sign (ω z) ∂(single β 0 (some Λ) a).toMeasure := by
  have h1 := tanh_le_plusBox hβ ha h hz
  have hc : Continuous fun ω : Site → Bool => sign (ω z) * sign (ω y) :=
    (Frozen.continuous_sign z).mul (Frozen.continuous_sign y)
  have h2 := Local.cov_word_nonneg hβ (s := 0) le_rfl ha (some Λ) [z, y] [y]
  have h3 := Local.integral_word_nonneg hβ (s := 0) le_rfl ha (some Λ) [y]
  have hs (b : Bool) : sign b * sign b = 1 := by rw [← sq, Color.sign_sq]
  simp only [Local.word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    mul_assoc, hs] at h2 h3
  rw [Color.plusBox, ← Local.integral_some _ _ _ _ hc] at h1
  exact (mul_le_mul_of_nonneg_right h1 h3).trans (sub_nonneg.mp h2)

/-- Outside the region the mean sign is one. -/
theorem mean_outside (hz : z ∉ Λ) :
    ∫ ω, sign (ω z) ∂(single β 0 (some Λ) a).toMeasure = 1 := by
  rw [Local.integral_some _ _ _ _ (Frozen.continuous_sign z), Local.plus_eq_average]
  have e : (fun b : ↥Λ → Bool => sign (Local.extend b z)) = fun _ => 1 := funext fun b => by
    rw [Local.extend_out b hz]
    rfl
  rw [e]
  exact ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS.average_const _ _ _

/-- The mean signs of a region are positive. -/
theorem mean_pos (hβ : 0 < β) (ha : ∀ z, 0 ≤ a z) (hΛ : ∀ z ∈ neighborhood Λ, 0 < a z) (z : Site) :
    0 < ∫ ω, sign (ω z) ∂(single β 0 (some Λ) a).toMeasure := by
  obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ w ∈ Λ, w 0 ≤ M := by
    obtain ⟨M, hM⟩ := (Λ.image fun w => w 0).bddAbove
    exact ⟨M, fun w hw => hM (by simpa using ⟨w, hw, rfl⟩)⟩
  have key (n : ℕ) : ∀ w : Site, M < w 0 + n →
      0 < ∫ ω, sign (ω w) ∂(single β 0 (some Λ) a).toMeasure := by
    induction n with
    | zero =>
      intro w hw
      rw [mean_outside fun h => by
        have := hM w h
        push_cast at hw
        omega]
      exact one_pos
    | succ n ih =>
      intro w hw
      by_cases h : w ∈ Λ
      · have h1 : w + Pi.single 0 1 ∈ adjacent w := Directional.mem_adjacent.mpr ⟨0, .inl rfl⟩
        have h2 := ih (w + Pi.single 0 1) (by
          push_cast at hw
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega)
        refine lt_of_lt_of_le (mul_pos ?_ h2) (mean_step hβ.le ha h1 h)
        exact tanh_pos (mul_pos hβ (mul_pos (hΛ w (subset_neighborhood Λ h))
          (hΛ _ (neighbour_mem h h1))))
      · rw [mean_outside h]
        exact one_pos
  refine key (M - z 0 + 1).toNat z ?_
  have := Int.self_le_toNat (M - z 0 + 1)
  omega

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end

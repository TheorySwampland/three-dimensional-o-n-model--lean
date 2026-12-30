module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Chain.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Turn.Entropy
import Mathlib.Tactic.Positivity

/-! The conditional information between two sparse sets at distance
larger than the block size. The error is a sum of local energies and
the inverse report parameter over all pairs of blocks. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Chain

open Filter MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Prior.Sheet (Thin)
open Block (energy Wing Suppressed)
open Turn (ensemble tilted pair_field)

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {B : ℝ}

theorem packed (hμ : IsFreeBoundaryState betaChi μ) (hB : 0 ≤ B) :
    ∃ (e : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∀ᶠ R : ℕ in atTop,
      ∀ {Λ : Finset Site} {o : ↥Λ} {f : ↥Λ → ℝ} {m : ℝ} {N : ℕ} {a b : Site} {P S Q : Finset Site},
      Isolated o f → 0 ≤ f → 0 ≤ m → energy μ m (80*R) ≤ 1 → R ≤ N →
      P ⊆ move a (box N) → Q ⊆ move b (box N) → S ∪ P ∪ Q ⊆ Λ →
      (∀ J ⊆ S ∪ P ∪ Q, Thin J B) →
      (∀ c ∈ P, Wing o f m R c) → (∀ d ∈ Q, Wing o f m R d) →
      (∀ c ∈ P, ∀ d ∈ Q, 12*(R:ℝ)+1 < dist c d) →
      (∀ c ∈ P, ∀ d ∈ Q, Suppressed f R c d (1 / t^e)) →
      Equator.Prior.cmi (ensemble (tilted f)) S P Q ≤
        (2*B)^2 * ((N:ℝ)/R)^4 * (2 * energy μ m (80*R) + C/t) := by
  obtain ⟨e,C,hC,h⟩ := pair_field hμ hB
  refine ⟨e,C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with t ht h₀
  filter_upwards [ht,eventually_ge_atTop 2] with R hr hR
  intro Λ o f m N a b P S Q hi hf hm he hN hp hq hs hh h₁ h₂ hcd hT
  have hx := NonGaussian.Threshold.boxSum_pos hμ (80*R)
  refine both _ hR hN hp hq hB (by unfold energy; positivity) hh fun x ha y hb J hj =>
    hr hi hf hm he (h₁ x ha) (h₂ y hb) (hcd x ha y hb) inter_subset_right inter_subset_right
      (hj.trans hs) (fun _ h => hh _ (h.trans hj)) (hT x ha y hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Chain
end

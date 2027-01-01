module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Band.Finish
import Mathlib.Tactic.Positivity

/-! Uniform affine approximation from finite-radius estimates on all dyadic curvature windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole

open Real Set

variable {a b C K s : ℝ} {n m j : ℕ} {f : ℝ → ℝ}

open Band (base small fee Fits)

theorem interpolate {K : ℝ} (hK : 0 < K) (n₀ : ℕ) :
    ∃ D > (0:ℝ), ∀ {f : ℝ → ℝ} {n₁ : ℕ}, n₀ ≤ n₁ →
      (∀ s ∈ Icc ((1/2:ℝ)^(80*n₁+160)) 1, |f s| ≤ K) →
      (∀ n ∈ Icc n₀ n₁, ∃ a b : ℝ,
        ∀ s ∈ Icc ((1/2:ℝ)^(80*n+160)) ((1/2:ℝ)^(80*n)),
          |f s-(a+b*s)| ≤ K*((2:ℝ)^n)^16*s^2) →
      ∃ a b : ℝ, |a| ≤ D ∧ |b| ≤ D ∧
        ∀ s ∈ Icc ((1/2:ℝ)^(80*n₁+160)) 1, |f s-(a+b*s)| ≤ D*s^(7/4:ℝ) := by
  have hC : 0 < fee K * (2^160:ℝ)^(7/4:ℝ) := by unfold fee Band.slopeCost; positivity
  obtain ⟨D,hD,he⟩ := Band.finish hK hC n₀
  refine ⟨D,hD,?_⟩
  intro f m hm hf h
  have ht (n : ℕ) : ∃ a b : ℝ, n ∈ Icc n₀ m → Fits f K n a b := by
    by_cases hn : n ∈ Icc n₀ m
    · obtain ⟨a,b,hs⟩ := h n hn
      exact ⟨a,b,fun _ => Band.soften hK hs⟩
    exact ⟨0,0,fun h => (hn h).elim⟩
  choose a b hab using ht
  exact ⟨a m,b m,he hm f _ _ hf fun _ hs => Band.windows hK hm hab hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole
end

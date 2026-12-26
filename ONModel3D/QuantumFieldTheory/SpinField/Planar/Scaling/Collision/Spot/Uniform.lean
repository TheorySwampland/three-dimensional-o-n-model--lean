module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Uniform.Rigid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Motion

/-! A positive separation persists throughout a fixed neighborhood.
On a smaller neighborhood each ordinary reading is bounded and close
to its value at the canonical mesh representative. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot

open Filter NonGaussian Harmonic QFTInfra.Foundation
open Harmonic.Spatial (point index)

variable {ι : Type} [Fintype ι] {X : ι → Point 2} {q : ι → Label}
    {ν : State} {z : UnitFn} {Δ ε : ℝ}

/-- The same bound works for every choice of ordinary magnetic signs. -/
theorem uniform_bound_on (h : SeparatedBound ν z) (hi : Function.Injective X) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ᶠ k : ℕ in atTop, ∀ q : ι → Label, Simple q →
      ∀ x : ι → Site, (∀ i, dist (point k (x i)) (X i) ≤ δ) → |read ν z q k x| ≤ B := by
  obtain ⟨δ, t, hδ, ht, hg⟩ := uniform_gap hi
  obtain ⟨B, hB, hb⟩ := separated_on (ι := ι) h ht
  refine ⟨δ, B, hδ, hB, ?_⟩
  filter_upwards [hg, hb] with k hk hl q hq x hx
  obtain ⟨h₀, h₁⟩ := hl q hq x (hk x hx)
  exact (abs_of_nonneg h₀).le.trans h₁

theorem uniform_on (h : SeparatedBound ν z) (hq : Simple q) (hi : Function.Injective X) (he : 0 < ε) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ᶠ k : ℕ in atTop, ∀ x : ι → Site,
      (∀ i, dist (point k (x i)) (X i) ≤ δ) →
        |read ν z q k x| ≤ B ∧ |read ν z q k x - read ν z q k (index k ∘ X)| ≤ ε := by
  obtain ⟨r, B, hr, hB, hb⟩ := uniform_bound_on h hi
  obtain ⟨s, hs, hu⟩ := Motion.uniform (motion_on h hq) hi he
  refine ⟨min r s, B, lt_min hr hs, hB, ?_⟩
  filter_upwards [hb, hu] with k hk hl x hx
  exact ⟨hk q hq x (fun i => (hx i).trans (min_le_left _ _)),
    hl x (fun i => (hx i).trans (min_le_right _ _))⟩

theorem uniform_bound (h : Regular ν z Δ) (hi : Function.Injective X) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ᶠ k : ℕ in atTop, ∀ q : ι → Label, Simple q →
      ∀ x : ι → Site, (∀ i, dist (point k (x i)) (X i) ≤ δ) → |read ν z q k x| ≤ B :=
  uniform_bound_on h.separated hi

theorem uniform (h : Regular ν z Δ) (hq : Simple q) (hi : Function.Injective X) (he : 0 < ε) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ᶠ k : ℕ in atTop, ∀ x : ι → Site,
      (∀ i, dist (point k (x i)) (X i) ≤ δ) →
        |read ν z q k x| ≤ B ∧ |read ν z q k x - read ν z q k (index k ∘ X)| ≤ ε :=
  uniform_on h.separated hq hi he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot

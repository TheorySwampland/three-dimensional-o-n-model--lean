module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Distance

/-! Uniform magnetic bounds at a fixed positive physical separation.
All magnetic labels share the given field unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot

open NonGaussian Harmonic Filter

variable {ι : Type} [Fintype ι] {ν : State} {z : UnitFn} {Δ t : ℝ}

/-- A uniform bound for separated magnetic words of a fixed length,
including reflected words with any distribution of signs. -/
theorem separated_on (h : SeparatedBound ν z) (ht : 0 < t) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k : ℕ in atTop, ∀ (q : ι → Label), Simple q →
      ∀ x : ι → Site, Scale.Gap x (t * (2:ℝ)^k) →
        0 ≤ read ν z q k x ∧ read ν z q k x ≤ B := by
  obtain ⟨M,hM,hb⟩ := h.apart t ht
  have hm : Tendsto Magnetic.mesh atTop atBot :=
    Ratio.tendsto_atBot_of_vanishing (Magnetic.vanishing tendsto_id)
  refine ⟨((Fintype.card ι).factorial:ℝ) * (1 + M)^Fintype.card ι,
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by positivity), ?_⟩
  filter_upwards [hm.eventually hb] with k hk q hq x hx
  refine value_bound h.free (z (Magnetic.mesh k)).property.le hq hM.le ?_
  intro i j hi hj
  have hij : i ≠ j := by
    rintro rfl
    rw [hi] at hj
    contradiction
  apply hk (x i - x j)
  change t ≤ ((2:ℝ)^k)⁻¹ * (‖x i - x j‖ + 1)
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), ← dist_eq_norm]
  exact (hx i j hij).trans (le_add_of_nonneg_right zero_le_one)

theorem separated (h : Regular ν z Δ) (ht : 0 < t) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k : ℕ in atTop, ∀ (q : ι → Label), Simple q →
      ∀ x : ι → Site, Scale.Gap x (t * (2:ℝ)^k) →
        0 ≤ read ν z q k x ∧ read ν z q k x ≤ B :=
  separated_on (ι := ι) h.separated ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot

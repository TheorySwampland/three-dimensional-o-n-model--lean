module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Orbit
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! An increasing observable is almost surely constant in a stationary
system. Rational level sets suffice, even for an unbounded observable.
A single positive sampling time controls the complete real orbit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law

open Filter MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]

theorem ae_step {T : X → X} (hT : MeasurePreserving T ρ ρ)
    {m : X → ℝ} (hm : Measurable m) (h : ∀ᵐ x ∂ρ, m x ≤ m (T x)) :
    ∀ᵐ x ∂ρ, m (T x) = m x := by
  have cuts (q : ℚ) : ∀ᵐ x ∂ρ, (q : ℝ) < m x ↔ (q : ℝ) < m (T x) := by
    let A := m ⁻¹' Ioi (q : ℝ)
    have ha : NullMeasurableSet A ρ := (hm measurableSet_Ioi).nullMeasurableSet
    have hs : A ≤ᵐ[ρ] T ⁻¹' A := by
      filter_upwards [h] with x hx
      exact fun hq => lt_of_lt_of_le hq hx
    exact eventuallyEqSet_iff.mp (ae_eq_of_ae_subset_of_measure_ge hs
      (hT.measure_preimage ha).le ha (measure_ne_top _ _))
  filter_upwards [h, ae_all_iff.mpr cuts] with x hx hq
  refine le_antisymm (le_of_not_gt fun hlt => ?_) hx
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn hlt
  exact h₁.not_gt ((hq q).mpr h₂)

/-- Stationarity at one sampling interval and monotonicity on the
whole orbit give one conull set valid for all real times. -/
theorem ae_constant {S : ℝ → X → X} {m : X → ℝ} {r : ℝ}
    (hr : 0 < r) (hT : MeasurePreserving (S r) ρ ρ)
    (hz : ∀ x, S 0 x = x) (ha : ∀ x s t, S (s + t) x = S s (S t x))
    (hm : ∀ s, Measurable (fun x => m (S s x)))
    (hmono : ∀ x, Monotone (fun s => m (S s x))) :
    ∀ᵐ x ∂ρ, ∀ t, m (S t x) = m x := by
  have hi (n : ℕ) : MeasurePreserving (S (n * r)) ρ ρ := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, show S 0 = id from funext hz]
      exact MeasurePreserving.id ρ
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul,
        show S (n * r + r) = S (n * r) ∘ S r from funext fun x => ha x _ _]
      exact ih.comp hT
  have he (n : ℕ) (s : ℝ) : ∀ᵐ x ∂ρ, m (S (s + n * r) x) = m (S s x) := by
    simp only [ha]
    refine ae_step (hi n) (hm s) (Eventually.of_forall fun x => ?_)
    rw [← ha]
    exact hmono x (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hr.le))
  have hb : ∀ᵐ x ∂ρ, ∀ n : ℕ,
      m (S (n * r) x) = m x ∧ m (S (-(n * r)) x) = m x := by
    refine ae_all_iff.mpr fun n => ?_
    filter_upwards [he n 0, he n (-(n * r))] with x hp hn
    rw [zero_add, hz] at hp
    rw [neg_add_cancel, hz] at hn
    exact ⟨hp, hn.symm⟩
  filter_upwards [hb] with x hx
  intro t
  obtain ⟨n, hn⟩ := exists_nat_gt (|t| / r)
  have ht := abs_le.mp ((div_lt_iff₀ hr).mp hn).le
  exact le_antisymm ((hmono x ht.2).trans_eq (hx n).1)
    ((hx n).2.symm.trans_le (hmono x ht.1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law

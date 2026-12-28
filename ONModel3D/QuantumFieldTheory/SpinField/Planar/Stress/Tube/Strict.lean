module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Tube.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A strict gain for a small pin implies a doubled gain for arbitrary
deletions in a tube covered by linearly many small boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Tube

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory NonGaussian Filter
open scoped Topology

private theorem scale {w n : ℕ} {c γ B : ℝ}
    (hb : 0 < B) (hw : 1 ≤ w) (hw' : (w : ℝ) ≤ γ * n) (hγ : γ ≤ c / (44 * (B + 1))) :
    1 ≤ ⌊c * n⌋₊ ∧ c * n ≤ 2 * (⌊c * n⌋₊ : ℝ) ∧
      B * (↑(22 * w : ℕ) : ℝ) ≤ ⌊c * n⌋₊ := by
  have he := hw'.trans (mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg _))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at he
  have hw'' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have h₁ : 1 ≤ c * n := by linarith only [he, hw'', mul_pos hb (show 0 < (w : ℝ) by positivity)]
  have hr : 1 ≤ ⌊c * n⌋₊ := Nat.le_floor (by simpa using h₁)
  have hr' : (1 : ℝ) ≤ ⌊c * n⌋₊ := by exact_mod_cast hr
  have hu : c * n ≤ 2 * (⌊c * n⌋₊ : ℝ) :=
    by linarith only [hr', Nat.lt_floor_add_one (c * n)]
  refine ⟨hr, hu, ?_⟩
  push_cast
  linarith only [he, hu, hw'']

/-- The exponent is independent of the relative separation and the covering
constant. The result holds at every lattice scale with a nonempty width range. -/
theorem thinDeletion_power (ht : Current.BoundedTwist) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c : ℝ, 0 < c → ∀ K : ℕ, ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ n w : ℕ, 1 ≤ w → (w : ℝ) ≤ γ * n →
      ∀ (Ω : Finset Site) (o : ↥Ω) (D E : Finset LatticeBond) (U S Z : Finset Site),
        E ⊆ D → D ⊆ XY.Current.internalBonds Ω →
        (∀ e ∈ D \ E, e.1 ∈ U ∧ target e ∈ U) →
        Z.card * w ≤ K * n →
        (∀ x ∈ U, ∃ z ∈ Z, ‖x - z‖ ≤ (10 : ℝ) * w) →
        (∀ x ∈ U, ∀ y ∈ S, c * n ≤ ‖x - y‖) →
        ∀ a : ↥Ω → Circle, marginal (region Ω S) (weight betaChi o D) a ≤
          Real.exp (C * γ ^ (2 * ε)) * marginal (region Ω S) (weight betaChi o E) a := by
  obtain ⟨σ,A,B,hσ,hA,hB,h,_⟩ := Thin.power ht
  let ε := σ - 1 / 2
  have hε : 0 < ε := sub_pos.mpr hσ
  refine ⟨ε, hε, ?_⟩
  intro c hc K
  refine ⟨88 * A ^ 2 * (↑(K + 1 : ℕ) : ℝ) / c * (44 / c) ^ (2 * ε),
    c / (44 * (B + 1)), by positivity, by positivity, ?_⟩
  intro γ hγ hγ₀ n w hw hw' Ω o D E U S Z hE hD hU hN hcov hs a

  obtain ⟨hr,hu,hb⟩ := scale hB hw hw' hγ₀
  have hsep (x) (hx : x ∈ U) (y) (hy : y ∈ S) :
      (⌊c * n⌋₊ : ℝ) ≤ ‖x - y‖ :=
    (Nat.floor_le (by positivity : 0 ≤ c * n)).trans (hs _ hx _ hy)
  have hN' : Z.card * w ≤ (K + 1) * n :=
    hN.trans (Nat.mul_le_mul_right n (Nat.le_succ K))
  refine marginal_upper_power o hE hD hU hc hε hγ hw hw' hr hu hN' hcov hsep hA.le ?_ a
  rw [show 1 / 2 + ε = σ by unfold ε; ring]
  exact fun z F => h _ _ (by omega) hb z Ω F S

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Tube
end

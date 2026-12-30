module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Mix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Limit.Average
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Limit.Average

/-! A bounded average of readings still converges when the temperature varies by row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Limit

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Contact.Outer.Multiply
open Equator.Loop.Time.Light (mesh)
open Planar.Recovery.Block.Refresh (clip clip_eq)
open Planar.Recovery.Plane.Arm.Product.Reset.Limit (rule_add)
open Collar (Reads mix_wave eventually_fit)
open Planar.Recovery.Plane.Hole (Reading)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {β : ℕ → Length.Band} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2} {a : ℕ → Spacing}
    {U : Ultrafilter ℕ} {D : Set ℂ}

theorem average (hπ : ∀ i, MeasurePreserving (π i) ρ (XY.freeState (β i)).toMeasure) (hG : MeasurePreserving G ρ μ.toMeasure)
    {I : Type} [Fintype I] {b : I → ℕ → Reading} {f : I → Field 2 → ℝ}
    (hb : ∀ j, Reads ρ π G a U D (b j) (f j)) :
    ∃ (c : ℕ → Reading) (g : Field 2 → ℝ), Reads ρ π G a U D c g ∧
      ∀ᶠ p in mesh U, ∀ w, (c p.1).wave p w =
        (∑ j, (b j p.1).wave p w) / ((Fintype.card I : ℝ) + 1) := by
  classical
  let n : ℝ := (Fintype.card I : ℝ) + 1
  have hn : 1 ≤ n := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hmain (s : Finset I) : ∃ (c : ℕ → Reading) (g : Field 2 → ℝ), Reads ρ π G a U D c g ∧
      ∀ᶠ p in mesh U, ∀ w, (c p.1).wave p w = (∑ j ∈ s, (b j p.1).wave p w) / n := by
    induction s using Finset.induction_on with
    | empty =>
      let o : Reading := ⟨∅, fun _ => 0, fun _ => by simp⟩
      refine ⟨fun _ => o, fun _ => 0, ⟨.of_forall fun _ k hk => absurd hk (Finset.notMem_empty k),
        measurable_const, fun _ => by simp, ?_⟩, .of_forall fun p w => ?_⟩
      · have hz (i : ℕ) : ∫ ξ, (o.value (π i ξ) - 0)^2 ∂ρ = 0 := by
          simp only [show ∀ σ, o.value σ = 0 from fun _ => rfl, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, integral_zero]
        simp only [hz]
        exact tendsto_const_nhds
      · rw [Finset.sum_empty, zero_div, Reading.wave]
        split_ifs <;> rfl
    | @insert j s hj ih =>
      obtain ⟨c, g, hc, hw⟩ := ih
      refine ⟨_, _, Collar.Reads.mix (rule_add hn) hπ hG hc (hb j), ?_⟩
      filter_upwards [hw, eventually_fit U c, eventually_fit U (b j)] with p hp h₁ h₂ w
      rw [mix_wave _ _ _ _ h₁ h₂, hp, Finset.sum_insert hj]
      have hs : |(b j p.1).wave p w + ∑ k ∈ s, (b k p.1).wave p w| ≤ n := by
        rw [← Finset.sum_insert (f := fun k => (b k p.1).wave p w) hj]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ =>
          (b k p.1).abs_wave_le_one p w).trans ?_)
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact (Nat.cast_le.mpr (Finset.card_le_univ _)).trans (le_add_of_nonneg_right zero_le_one)
      rw [← add_div, add_comm]
      refine clip_eq ?_
      rw [abs_div, abs_of_nonneg (zero_le_one.trans hn)]
      exact div_le_one_of_le₀ hs (zero_le_one.trans hn)
  exact hmain Finset.univ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Limit
end

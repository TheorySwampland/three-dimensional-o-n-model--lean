module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Gram.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Refresh
import Mathlib.Tactic.Ring

/-! A normalized finite sum of products of readings is again a reading
with a magnetic limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset.Limit

open Critical Scaling Filter MeasureTheory StatisticalMechanics
open Scaling.Equator.Contact.Outer.Multiply
open Scaling.Equator.Loop.Time.Light (Index Patch mesh)
open Recovery.Block.Refresh (clip clip_bound clip_eq measurable_clip)
open Collar (Rule Reads mix mix_wave eventually_fit)
open Hole (Reading)

private theorem clip_sub (x y : ℝ) : |clip x - clip y| ≤ |x - y| := by
  unfold clip
  rw [max_comm (-1), max_comm (-1), min_comm 1, min_comm 1]
  exact (abs_max_sub_max_le_abs _ _ _).trans (abs_inf_sub_inf_le_abs _ _ _)

private theorem rule_add {n : ℝ} (hn : 1 ≤ n) : Rule 2 (fun x y => clip (x + y / n)) where
  nonneg := zero_le_two
  measurable := measurable_clip.comp (measurable_fst.add (measurable_snd.div_const n))
  le_one x y := clip_bound _
  modulus x y x' y' := by
    have h := clip_sub (x + y / n) (x' + y' / n)
    have h₁ : |clip (x + y / n) - clip (x' + y' / n)| ≤ 2 := (abs_sub _ _).trans
      ((add_le_add (clip_bound _) (clip_bound _)).trans_eq one_add_one_eq_two)
    have h₂ : |x + y / n - (x' + y' / n)| ≤ |x - x'| + |y - y'| := by
      rw [show x + y / n - (x' + y' / n) = (x - x') + (y - y') / n by ring]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_div, abs_of_nonneg (zero_le_one.trans hn)]
      exact div_le_self (abs_nonneg _) hn
    rw [← sq_abs]
    nlinarith only [h, h₁, h₂, abs_nonneg (clip (x + y / n) - clip (x' + y' / n))]

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2} {a : ℕ → Spacing}
    {U : Ultrafilter ℕ} {D : Set ℂ}

theorem average (hπ : ∀ i, MeasurePreserving (π i) ρ ν.toMeasure) (hG : MeasurePreserving G ρ μ.toMeasure)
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
      refine ⟨_, _, Reads.mix (rule_add hn) hπ hG hc (hb j), ?_⟩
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset.Limit
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Final

/-! Compare two chains through their last marks. Outside a set depending on the radii of the prefix the last marks are compared site by site, and the marked time on that set is kept apart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory
open Bridge Bridge.Chain
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {σ τ τ₁ τ₂ τ₃ φ φ₁ φ₂ φ₃ χ : I → ℝ≥0∞} {q r : I → ℝ} {u : I} {W : Reading I} {ε : ℝ≥0∞}
  {l : List (I → ℝ≥0∞)} {B : (I → ℝ) → Set I}

/-- The expected last mark on the set B, chosen after the marks l. -/
def part (σ : I → ℝ≥0∞) (l : List (I → ℝ≥0∞)) (φ τ : I → ℝ≥0∞) (B : (I → ℝ) → Set I)
    (q : I → ℝ) : ℝ≥0∞ :=
  mass g σ l (fun u r => ∑ y, (B r).indicator (fun y => φ y * beat g τ u y r) y) q

/-- Site dependence with measurable membership at every site. -/
def Seen (B : (I → ℝ) → Set I) : Prop := ∀ y, MeasurableSet {r | y ∈ B r}

omit [Fintype I] [DecidableEq I] in
theorem measurable_indicator (hB : Seen B) {F : I → Reading I} (hF : ∀ y, Measurable (F y)) (y : I) :
    Measurable fun r => (B r).indicator (fun y => F y r) y := by
  classical
  simp only [Set.indicator_apply]
  exact Measurable.ite (hB y) (hF y) measurable_const

omit [DecidableEq I] in
theorem measurable_part (hB : Seen B) (φ τ : I → ℝ≥0∞) (u : I) :
    Measurable fun r => ∑ y, (B r).indicator (fun y => φ y * beat g τ u y r) y :=
  Finset.measurable_sum _ fun y _ =>
    measurable_indicator hB (fun y => (measurable_beat g τ u y).const_mul _) y

omit [DecidableEq I] in
theorem measurable_beats (φ τ : I → ℝ≥0∞) (u : I) :
    Measurable fun r => ∑ y, φ y * beat g τ u y r :=
  Finset.measurable_sum _ fun y _ => (measurable_beat g τ u y).const_mul _

/-- A weight W of the prefix radii is allowed on all terms. -/
theorem weigh_compare (hq : 0 ≤ q) (hW : Measurable W)
    (h : ∀ r u y, 0 ≤ r → r ≤ q → y ∉ B r →
      φ₁ y * beat g τ₁ u y r ≤ φ₂ y * beat g τ₂ u y r +
        ε * (φ₃ y * beat g τ₃ u y r + χ y * ENNReal.ofReal (response g r u y))) :
    mass g σ l (fun u r => W r * ∑ y, φ₁ y * beat g τ₁ u y r) q ≤
      mass g σ l (fun u r => W r * ∑ y, φ₂ y * beat g τ₂ u y r) q +
        ε * (mass g σ l (fun u r => W r * ∑ y, φ₃ y * beat g τ₃ u y r) q +
          mass g σ l (fun u r => W r * leg g χ u r) q) +
        mass g σ l (fun u r => W r * ∑ y, (B r).indicator (fun y => φ₁ y * beat g τ₁ u y r) y) q := by
  have m₂ (u) : Measurable fun r => W r * ∑ y, φ₂ y * beat g τ₂ u y r :=
    hW.mul (measurable_beats g φ₂ τ₂ u)
  have m₃ (u) : Measurable fun r => W r * ∑ y, φ₃ y * beat g τ₃ u y r :=
    hW.mul (measurable_beats g φ₃ τ₃ u)
  have m₄ (u) : Measurable fun r => W r * leg g χ u r := hW.mul (measurable_leg g χ u)
  have m₅ (u) : Measurable fun r => W r * (∑ y, φ₃ y * beat g τ₃ u y r) + W r * leg g χ u r :=
    (m₃ u).add (m₄ u)
  have m₆ (u) : Measurable fun r => W r * (∑ y, φ₂ y * beat g τ₂ u y r) +
      ε * (W r * (∑ y, φ₃ y * beat g τ₃ u y r) + W r * leg g χ u r) :=
    (m₂ u).add ((m₅ u).const_mul ε)
  rw [← mass_add g m₃,← mass_scale g m₅,← mass_add g m₂,← mass_add g m₆]
  refine mass_mono g hq fun u r h₀ h₁ => ?_
  have he : W r * (∑ y, φ₂ y * beat g τ₂ u y r) + ε * (W r * (∑ y, φ₃ y * beat g τ₃ u y r) +
      W r * leg g χ u r) + W r * ∑ y, (B r).indicator (fun y => φ₁ y * beat g τ₁ u y r) y =
      W r * ∑ y, (φ₂ y * beat g τ₂ u y r +
        ε * (φ₃ y * beat g τ₃ u y r + χ y * ENNReal.ofReal (response g r u y)) +
        (B r).indicator (fun y => φ₁ y * beat g τ₁ u y r) y) := by
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,leg]
    ring
  rw [he]
  refine mul_le_mul_right (Finset.sum_le_sum fun y _ => ?_) _
  by_cases hy : y ∈ B r
  · rw [Set.indicator_of_mem hy]
    exact le_add_self
  · rw [Set.indicator_of_notMem hy,add_zero]
    exact h r u y h₀ h₁ hy

theorem load_compare (hq : 0 ≤ q)
    (h : ∀ r u y, 0 ≤ r → r ≤ q → y ∉ B r →
      φ₁ y * beat g τ₁ u y r ≤ φ₂ y * beat g τ₂ u y r +
        ε * (φ₃ y * beat g τ₃ u y r + χ y * ENNReal.ofReal (response g r u y))) :
    load g σ (l ++ [φ₁]) τ₁ q ≤ load g σ (l ++ [φ₂]) τ₂ q +
      ε * (load g σ (l ++ [φ₃]) τ₃ q + load g σ l χ q) + part g σ l φ₁ τ₁ B q := by
  have hw := weigh_compare g (σ := σ) (l := l) hq (W := fun _ => 1) measurable_const h
  simp only [one_mul,← load_append g hq] at hw
  exact hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Mark

/-! Readings after a prefix which stops at a time mark. The set on which
the later time is measured is chosen from the residual radii and from the
active vertex, so it is read inside the reading of the prefix. The volume
of the set is weighted with the continuation of the path to its terminal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open MeasureTheory
open scoped ENNReal

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {α φ τ : I → ℝ≥0∞} {P : Reading I} {A B : (I → ℝ) → I → Finset I} {c : ℝ≥0∞}
  {Φ Ψ : I → Reading I} {q : I → ℝ}

/-- Start in the weight `α`, follow the path to a site `x` of the window `φ`
and read `Φ x` at the radii left there. -/
def first (α φ : I → ℝ≥0∞) (Φ : I → Reading I) (q : I → ℝ) : ℝ≥0∞ :=
  ∑ a, α a * ∑ x, φ x * act (bare g a x) (Φ x) q

/-- End the path in the terminal weight `τ`. -/
def ending (τ : I → ℝ≥0∞) (y : I) : Reading I :=
  fun r => ∑ b, τ b * act (bare g y b) (Z g) r

/-- From the active vertex `x` follow the path to a site of the set `A r x`,
chosen from the present radii `r`, with weight `c` per site. -/
def after (A : (I → ℝ) → I → Finset I) (c : ℝ≥0∞) (Φ : I → Reading I) (x : I) :
    Reading I :=
  fun r => ∑ y ∈ A r x, c * act (bare g x y) (Φ y) r

/-- The time on the chosen set after the first mark, in units `1/c`, with the
terminal weight `τ` and the reading `P` of the prefix. -/
def marked (α φ : I → ℝ≥0∞) (P : Reading I) (A : (I → ℝ) → I → Finset I) (c : ℝ≥0∞)
    (τ : I → ℝ≥0∞) (q : I → ℝ) : ℝ≥0∞ :=
  first g α φ (fun x r => P r * after g A c (ending g τ) x r) q

/-- The mass of the continuations which end in the chosen set. -/
def ended (α φ : I → ℝ≥0∞) (P : Reading I) (A : (I → ℝ) → I → Finset I) (q : I → ℝ) :
    ℝ≥0∞ :=
  first g α φ (fun x r => P r * after g A 1 (fun _ => Z g) x r) q

/-- The number of sites of the chosen set, weighted with the prefix and with the
continuation from the first mark to the terminal weight `τ`. -/
def volume (α φ : I → ℝ≥0∞) (A : (I → ℝ) → I → Finset I) (τ : I → ℝ≥0∞) (q : I → ℝ) :
    ℝ≥0∞ :=
  first g α φ (fun x r => ((A r x).card : ℝ≥0∞) * ending g τ x r) q

theorem first_mono (hq : 0 ≤ q) (h : ∀ x r, 0 ≤ r → r ≤ q → Φ x r ≤ Ψ x r) :
    first g α φ Φ q ≤ first g α φ Ψ q :=
  Finset.sum_le_sum fun _ _ => mul_le_mul' le_rfl (Finset.sum_le_sum fun x _ =>
    mul_le_mul' le_rfl (Marks.below _ hq (h x)))

omit [Fintype I] in
theorem after_mono (h : ∀ r x, A r x ⊆ B r x) (x : I) (r : I → ℝ) :
    after g A c Φ x r ≤ after g B c Φ x r :=
  Finset.sum_le_sum_of_subset (h r x)

theorem marked_mono (hq : 0 ≤ q) (h : ∀ r x, A r x ⊆ B r x) :
    marked g α φ P A c τ q ≤ marked g α φ P B c τ q :=
  first_mono g hq fun x r _ _ => mul_le_mul' le_rfl (after_mono g h x r)

theorem ended_mono (hq : 0 ≤ q) (h : ∀ r x, A r x ⊆ B r x) :
    ended g α φ P A q ≤ ended g α φ P B q :=
  first_mono g hq fun x r _ _ => mul_le_mul' le_rfl (after_mono g h x r)

theorem volume_mono (hq : 0 ≤ q) (h : ∀ r x, A r x ⊆ B r x) :
    volume g α φ A τ q ≤ volume g α φ B τ q :=
  first_mono g hq fun x r _ _ => mul_le_mul' (by exact_mod_cast Finset.card_le_card (h r x)) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end

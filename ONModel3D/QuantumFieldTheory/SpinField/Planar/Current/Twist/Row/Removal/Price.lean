module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Ghost
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Walk.Total

/-! Total price of an endpoint chart on the graph with the field erased.
The original labels may coincide after the boundary identification. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal

open NonGaussian MeasureTheory
open NonGaussian.Bridge (ordinary ordinary_total response response_nonneg)
open Scaling.Thermal.Length.Weak (ghost erase erase_nonneg response_erase)
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Bridge.Graph I E) (P : Site → I) {S : Finset I} {h : ℝ}
    {hh : 0 ≤ h} {Q : Option I → ℝ} {Z D : Finset Site} {x : I}

/-- The initial price is bounded by the mean on all original labels.
The field radius is set to zero on the ordinary bridge only. -/
theorem initial (hQ : 0 ≤ Q) (hZ : Z ⊆ D) :
    (∑ b ∈ Z.image (some ∘ P), ∑' w, ordinary (ghost G S hh) (erase*Q) (some x) b w) ≤
      ENNReal.ofReal (D.card * Jump.mean G (Q ∘ some) P D x) := by
  refine (Finset.sum_image_le_of_nonneg (f := fun b =>
    ∑' w, ordinary (ghost G S hh) (erase*Q) (some x) b w) (fun _ _ => zero_le)).trans ?_
  simp only [Function.comp_apply,ordinary_total _ (mul_nonneg erase_nonneg hQ),response_erase]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hZ (fun _ _ _ => zero_le)).trans_eq ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => response_nonneg G (Q ∘ some) x (P i))]
  by_cases hD : D = ∅
  · simp [hD]
  have hd : (D.card:ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr (Finset.ne_empty_iff_nonempty.mp hD)
  rw [Jump.mean,mul_div_cancel₀ _ hd]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : ℝ} {l : List Budget.Segment} {F : Height.Event (Option I) Ω} {s : ℕ}

theorem price (hQ : 0 ≤ Q) (hZ : Z ⊆ box (3*s)) {d : ℝ} (hd : 0 ≤ d)
    (hstep : ∀ i < l.length,
      let M := Height.mass μ (Z.image (some ∘ P)) (ordinary (ghost G S hh) (erase*Q) (some x)) a l F
      M (i+1) ≤ ENNReal.ofReal d * M i) :
    Height.total μ (Z.image (some ∘ P)) (ordinary (ghost G S hh) (erase*Q) (some x))
      (Height.weight a l F) ≤ ENNReal.ofReal (d^l.length) *
        ENNReal.ofReal ((box (3*s)).card * Jump.mean G (Q ∘ some) P (box (3*s)) x) :=
  (total_uniform hd hstep).trans (mul_le_mul_right (initial G P hQ hZ) _)

theorem price_drop (hQ : 0 ≤ Q) (hZ : Z ⊆ box (3*s)) {d : Budget.Segment → ℝ}
    (hd : ∀ b ∈ l, 0 ≤ d b) {p : ℕ} {X : ℕ → ℝ} {η : ℝ} {k₀ k J N : ℕ}
    (hl : Budget.Admissible X η k₀ k J N l) (ha : 0 ≤ a)
    (hstep : ∀ i (hi : i < l.length), p ≤ i →
      let M := Height.mass μ (Z.image (some ∘ P)) (ordinary (ghost G S hh) (erase*Q) (some x)) a l F
      M (i+1) ≤ ENNReal.ofReal (d l[i]) * M i) :
    Height.total μ (Z.image (some ∘ P)) (ordinary (ghost G S hh) (erase*Q) (some x))
      (Height.weight a l F) ≤ ENNReal.ofReal (((l.drop p).map d).prod) *
        ENNReal.ofReal ((box (3*s)).card * Jump.mean G (Q ∘ some) P (box (3*s)) x) :=
  (total_drop hd (fun i hi _ => Height.mass_decreasing hl ha i hi) hstep).trans
    (mul_le_mul_right (initial G P hQ hZ) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal

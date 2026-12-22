module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Split

/-! Stop the marked and unmarked readings at exactly the same first
entrance. The protected sites have their initial radii because they
could not occur on a successful strict prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked

open MeasureTheory Filter Height
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)
    {q : I → ℝ} {f : (I → ℝ) → ℝ≥0∞}

def screened (q : I → ℝ) (a : I) (T : Finset I) (f : (I → ℝ) → ℝ≥0∞)
    (hit good : I → Prop) :=
  ∑ b ∈ T, ∑' w, if First hit good w then read g q a b f w else 0

theorem first_sum (q : I → ℝ) (a : I) (T : Finset I) (hf : Measurable f) (hit good : I → Prop) :
    screened g q a T f hit good = ∑' p : Cut hit good, arrival g q a p.val.2 p.val.1
      (fun h => ∑ b ∈ T, total g (h 0) p.val.2 b f) := by
  simp_rw [arrival_sum g T q a _ _ (fun b => total_measurable g _ b hf)]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hs (w) (h : (if First hit good w then read g q a b f w else 0) ≠ 0) :
      First hit good w := of_not_not fun hn => h (ite_eq_right hn)
  rw [Cut.supported _ hs]
  refine tsum_congr fun p => ?_
  exact (tsum_congr fun v => ite_eq_left (p.valid v)).trans (suffix g q a b hf p.val.1 p.val.2)

theorem transfer (hq : 0 ≤ q) (a : I) (D T : Finset I) (hit good : I → Prop)
    (hf : Measurable f) (r : ℝ≥0∞)
    (h : ∀ j, hit j → ∀ q', 0 ≤ q' → q' ≤ q → (∀ z, hit z ∨ ¬good z → q' z = q z) →
      (∑ b ∈ D, total g q' j b f) ≤ r * ∑ b ∈ T, ENNReal.ofReal (response g q' j b)) :
    screened g q a D f hit good ≤ r * screened g q a T 1 hit good := by
  rw [first_sum g q a D hf,first_sum g q a T (f := 1) measurable_const,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun p => ?_
  have hm : Measurable (fun t : History I => ∑ b ∈ T, total g (t 0) p.val.2 b 1) :=
    Finset.measurable_sum T fun b _ => total_measurable g _ b (f := 1) measurable_const
  rw [← arrival_const_mul g _ _ _ _ _ hm]
  refine arrival_mono g hq fun t ht ht' hu => ?_
  simp only [total_one g ht]
  refine h _ p.property.1 _ ht ht' fun z hz => hu z fun hmem => ?_
  exact hz.elim (p.property.2.1 _ hmem) (fun hn => hn (p.property.2.2 _ hmem))

theorem change_end (hq : 0 ≤ q) (h₁ : q ≤ 1)
    (a : I) (D T Y : Finset I) (hit good : I → Prop)
    (hY : ∀ y ∈ Y, q y = 1 ∧ ¬good y) {m : ℝ} (hm : 0 < m) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ j, hit j → ∀ q', 0 ≤ q' → q' ≤ q → (∀ z, hit z ∨ ¬good z → q' z = q z) →
      Trial.markMass g q' j D Y / m ≤ r * ∑ b ∈ T, response g q' j b) :
    screened g q a D (fun v => ENNReal.ofReal (unitTime Y m v)) hit good ≤
      ENNReal.ofReal r * screened g q a T 1 hit good := by
  refine transfer g hq a D T hit good (measurable_unitTime Y m).ennreal_ofReal _ ?_
  intro j hj z hz hu hh
  have he (y) (hy : y ∈ Y) : z y = 1 := (hh y (.inr (hY y hy).2)).trans (hY y hy).1
  unfold total
  rw [row_first g hz (hu.trans h₁) j D he hm,← ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => response_nonneg g z j _),← ENNReal.ofReal_mul hr]
  exact ENNReal.ofReal_le_ofReal (h j hj z hz hu hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked
end

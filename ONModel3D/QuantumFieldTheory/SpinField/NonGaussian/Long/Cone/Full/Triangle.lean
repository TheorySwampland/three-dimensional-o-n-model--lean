module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Weaken
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Result

/-! Means along the bridges between two sites, and the triangle for a whole window of short legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory
open Bridge Bridge.Chain Bridge.Chain.Marks
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {q r v κ : I → ℝ} {a b x : I} {n : ℕ}

/-- The mean of a function of the final radii along the bridges from a to b. -/
abbrev mean (q : I → ℝ) (a b : I) (f : (I → ℝ) → ℝ) : ℝ := ∫ t, f (t 0) ∂Marked.law g q a b

/-- The mark at x together with the weight for lost time. -/
def marked (v : I → ℝ) (n : ℕ) (q : I → ℝ) (x : I) (r : I → ℝ) : ℝ := (q x-r x) * left v n q r

theorem mean_nonneg (hq : 0 ≤ q) {f : (I → ℝ) → ℝ} (h : ∀ r, 0 ≤ r → r ≤ q → 0 ≤ f r) (a b : I) :
    0 ≤ mean g q a b f :=
  integral_nonneg_of_ae ((Marked.law_bound g a b hq).mono fun _ ht => h _ ht.1 ht.2)

omit [DecidableEq I] in
/-- The triangle for a leg window in one graph. -/
theorem window_triangle (hr : 0 ≤ r) (hκ : 0 ≤ κ) (a x : I) :
    (∑ b, ∑ c, κ b * κ c * pairResponse g r b c x) * response g r a x ≤
      2 * (∑ b, κ b * response g r b x) * ∑ b, κ b * pairResponse g r a b x := by
  have h (b c : I) : κ b * κ c * pairResponse g r b c x * response g r a x ≤
      κ c * response g r c x * (κ b * pairResponse g r a b x) +
        κ b * response g r b x * (κ c * pairResponse g r a c x) := by
    have ht := mul_le_mul_of_nonneg_left (pairResponse_triangle g hr b c a x)
      (mul_nonneg (hκ b) (hκ c))
    rw [pairResponse_comm g r b a,pairResponse_comm g r c a] at ht
    linarith only [ht]
  calc
    _ = ∑ b, ∑ c, κ b * κ c * pairResponse g r b c x * response g r a x := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_mul ..
    _ ≤ ∑ b, ∑ c, (κ c * response g r c x * (κ b * pairResponse g r a b x) +
        κ b * response g r b x * (κ c * pairResponse g r a c x)) :=
      Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => h b c
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul_sum]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Cluster.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Score

/-! Products controlled by single-coordinate moments in either law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory

namespace Cluster

variable {E : Type} [MeasurableSpace E] {P : Measure E} {f g h : E → ℝ} {A B C : ℝ}

private theorem square_le {G : E → ℝ} (hf : Measurable f) (hg : Integrable G P)
    (h : ∀ x, f x ^ 2 ≤ G x) (hu : (∫ x, G x ∂P) ≤ A) : Square P f A := by
  have hi : Integrable (fun x => f x ^ 2) P :=
    hg.mono_nonneg (hf.pow_const 2).aestronglyMeasurable
      (.of_forall fun _ => sq_nonneg _) (.of_forall h)
  exact ⟨hf, hi, (integral_mono hi hg h).trans hu⟩

theorem Square.product (hf : Square P (fun x => f x ^ 2) A)
    (hg : Square P (fun x => g x ^ 2) B) (hm : Measurable f) (hn : Measurable g) :
    Square P (f * g) (A + B) := by
  refine square_le (hm.mul hn) (hf.integrable.add hg.integrable) ?_ ?_
  · intro x
    simp only [Pi.mul_apply, Pi.add_apply, mul_pow]
    nlinarith [sq_nonneg (f x ^ 2 - g x ^ 2)]
  rw [integral_add' hf.integrable hg.integrable]
  exact add_le_add hf.le hg.le

private theorem product_three_sq (x y z : ℝ) :
    (x * y * z) ^ 2 ≤ (x ^ 3) ^ 2 + (y ^ 3) ^ 2 + (z ^ 3) ^ 2 := by
  let m := max (max (x ^ 2) (y ^ 2)) (z ^ 2)
  have hx : x ^ 2 ≤ m := le_max_of_le_left (le_max_left _ _)
  have hy : y ^ 2 ≤ m := le_max_of_le_left (le_max_right _ _)
  have hz : z ^ 2 ≤ m := le_max_right _ _
  have hm : 0 ≤ m := (sq_nonneg _).trans hx
  rw [mul_pow, mul_pow]
  calc
    _ ≤ m * m * m := by gcongr
    _ = m ^ 3 := by ring
    _ ≤ _ := by
      dsimp only [m]
      rcases le_total (max (x ^ 2) (y ^ 2)) (z ^ 2) with h | h
      · rw [max_eq_right h]
        exact (show (z ^ 2) ^ 3 = (z ^ 3) ^ 2 by ring).trans_le
          (le_add_of_nonneg_left (by positivity))
      rw [max_eq_left h]
      apply le_add_of_le_of_nonneg _ (by positivity)
      rcases le_total (x ^ 2) (y ^ 2) with h' | h'
      · rw [max_eq_right h']
        exact (show (y ^ 2) ^ 3 = (y ^ 3) ^ 2 by ring).trans_le
          (le_add_of_nonneg_left (by positivity))
      rw [max_eq_left h']
      exact (show (x ^ 2) ^ 3 = (x ^ 3) ^ 2 by ring).trans_le
        (le_add_of_nonneg_right (by positivity))

theorem Square.triple (hf : Square P (fun x => f x ^ 3) A)
    (hg : Square P (fun x => g x ^ 3) B) (hh : Square P (fun x => h x ^ 3) C)
    (hm : Measurable f) (hn : Measurable g) (ho : Measurable h) :
    Square P (f * g * h) (A + B + C) := by
  refine square_le ((hm.mul hn).mul ho) ((hf.integrable.add hg.integrable).add hh.integrable)
    (fun _ => product_three_sq _ _ _) ?_
  rw [integral_add' (hf.integrable.add hg.integrable) hh.integrable,
    integral_add' hf.integrable hg.integrable]
  exact add_le_add (add_le_add hf.le hg.le) hh.le

/-- Only marginal moments enter. This permits a comparison with a law
in which one of the scores has been made independent of the others. -/
def Envelope {n : ℕ} (P : Measure E) (F : Fin n → E → ℝ) (c B R : ℝ) : Prop :=
  ∀ k d, Square P (fun x => F k x ^ d) (scoreCost c B (2*d) * (R ^ d) ^ 2)

variable {n : ℕ} {F : Fin n → E → ℝ} {c R : ℝ}

theorem Envelope.one (h : Envelope P F c B R) (k : Fin n) :
    Square P (F k) (scoreCost c B 2 * R ^ 2) := by
  simpa only [pow_one, Nat.mul_one] using h k 1

theorem Envelope.two (h : Envelope P F c B R) (k l : Fin n) :
    Square P (F k * F l) ((2 * scoreCost c B 4) * (R ^ 2) ^ 2) := by
  rw [two_mul, add_mul]
  exact (h k 2).product (h l 2) (h.one k).measurable (h.one l).measurable

theorem Envelope.three (h : Envelope P F c B R) (k l m : Fin n) :
    Square P (F k * F l * F m) ((3 * scoreCost c B 6) * (R ^ 3) ^ 2) := by
  refine ((h k 3).triple (h l 3) (h m 3) (h.one k).measurable
    (h.one l).measurable (h.one m).measurable).mono ?_
  change scoreCost c B 6 * _ + scoreCost c B 6 * _ + scoreCost c B 6 * _ ≤ _
  exact le_of_eq (by ring)

end Cluster

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end

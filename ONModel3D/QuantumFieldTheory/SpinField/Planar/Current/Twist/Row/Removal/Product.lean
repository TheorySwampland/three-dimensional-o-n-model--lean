module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Mass

/-! The price of a sequence of screens on one fixed terminal set.
A block of initial screens may be charged at full price. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal

open NonGaussian NonGaussian.Budget MeasureTheory
open scoped ENNReal

variable {M : ℕ → ℝ≥0∞} {l : List Segment} {p : ℕ} {d : Segment → ℝ}

/-- The factors are ratios of the integrated masses. If the mass vanishes,
the remaining masses vanish as well and the same identity holds. -/
theorem ratio_product {n : ℕ} (hf : M 0 ≠ ∞) (hm : ∀ i < n, M (i+1) ≤ M i) :
    M n = (∏ i ∈ Finset.range n, M (i+1) / M i) * M 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih fun i hi => hm i (by omega)
    have hn : M n ≠ ∞ := ne_top_of_le_ne_top hf (by
      have aux (i : ℕ) (hi : i ≤ n) : M i ≤ M 0 := by
        induction i with
        | zero => exact le_rfl
        | succ i ih => exact (hm i (by omega)).trans (ih (by omega))
      exact aux n le_rfl)
    rw [Finset.prod_range_succ_comm, mul_assoc, ← h]
    by_cases hz : M n = 0
    · have hz' := nonpos_iff_eq_zero.mp ((hm n (Nat.lt_succ_self n)).trans hz.le)
      rw [hz, hz', mul_zero]
    exact (ENNReal.div_mul_cancel hz hn).symm

theorem product_drop (hd : ∀ s ∈ l, 0 ≤ d s)
    (hfirst : ∀ i < l.length, i < p → M (i+1) ≤ M i)
    (hstep : ∀ i (hi : i < l.length), p ≤ i → M (i+1) ≤ ENNReal.ofReal (d l[i]) * M i) :
    M l.length ≤ ENNReal.ofReal (((l.drop p).map d).prod) * M 0 := by
  induction l generalizing M p with
  | nil => simp
  | cons s l ih =>
    have hl := List.forall_mem_cons.mp hd
    cases p with
    | zero =>
      have ht := ih (M := fun i => M (i+1)) (p := 0) hl.2 (by simp)
        (fun i hi _ => by simpa only [List.getElem_cons_succ] using hstep (i+1) (Nat.succ_lt_succ hi) (Nat.zero_le _))
      have hs : M 1 ≤ ENNReal.ofReal (d s) * M 0 := by
        exact hstep 0 (Nat.zero_lt_succ _) le_rfl
      simp only [List.length_cons,List.drop_zero,List.map_cons,List.prod_cons,
        ENNReal.ofReal_mul hl.1]
      rw [mul_comm (ENNReal.ofReal (d s)),mul_assoc]
      exact ht.trans (mul_le_mul_right hs _)
    | succ p =>
      have ht := ih (M := fun i => M (i+1)) (p := p) hl.2
        (fun i hi hp => hfirst (i+1) (by simpa) (Nat.succ_lt_succ hp))
        (fun i hi hp => by simpa only [List.getElem_cons_succ] using hstep (i+1) (Nat.succ_lt_succ hi) (Nat.succ_le_succ hp))
      exact ht.trans (mul_le_mul_right (hfirst 0 (by simp) (Nat.zero_lt_succ p)) _)

variable {I Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Finset I}
    {B : I → List I → ℝ≥0∞} {a : ℝ} {E : Height.Event I Ω}

theorem total_drop [IsProbabilityMeasure μ] (hd : ∀ s ∈ l, 0 ≤ d s)
    (hfirst : ∀ i < l.length, i < p → Height.mass μ T B a l E (i+1) ≤ Height.mass μ T B a l E i)
    (hstep : ∀ i (hi : i < l.length), p ≤ i →
      Height.mass μ T B a l E (i+1) ≤ ENNReal.ofReal (d l[i]) * Height.mass μ T B a l E i) :
    Height.total μ T B (Height.weight a l E) ≤
      ENNReal.ofReal (((l.drop p).map d).prod) * (∑ b ∈ T, ∑' w, B b w) := by
  have h := product_drop hd hfirst hstep
  rw [Height.mass_zero,Height.mass,List.take_length] at h
  exact h

theorem total_uniform [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ i < l.length, Height.mass μ T B a l E (i+1) ≤
      ENNReal.ofReal c * Height.mass μ T B a l E i) :
    Height.total μ T B (Height.weight a l E) ≤
      ENNReal.ofReal (c^l.length) * (∑ b ∈ T, ∑' w, B b w) := by
  simpa only [List.drop_zero,List.map_const',List.prod_replicate] using
    total_drop (d := fun _ => c) (p := 0) (fun _ _ => hc) (by simp)
      (fun i hi _ => hstep i hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal

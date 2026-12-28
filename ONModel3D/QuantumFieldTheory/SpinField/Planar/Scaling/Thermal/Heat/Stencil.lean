module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Recurrence

/-! Finite coefficients for the short-distance polynomial. The same
coefficients work on every column and at every starting width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Dyadic

open Filter Finset
open scoped Topology

variable {m : ℕ} {a : ℝ} {r : List ℝ}

/-- Add one normalized factor to an existing stencil. -/
private def extend (a : ℝ) (c : Fin m → ℝ) (i : Fin (m+1)) : ℝ :=
  Fin.cases (motive := fun _ => ℝ) 0 (fun j => c j / (1-a)) i -
    Fin.lastCases (motive := fun _ => ℝ) 0 (fun j => c j * a / (1-a)) i

private theorem extend_apply (c : Fin m → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    (∑ i, extend a c i * x (n + i.val)) = ∑ j, c j * factor a x (n + j.val) := by
  simp only [extend, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun i =>
    Fin.lastCases (motive := fun _ => ℝ) 0 (fun j => c j * a / (1-a)) i * x (n + i.val))]
  simp only [Fin.cases_zero, Fin.cases_succ, Fin.lastCases_castSucc, Fin.lastCases_last,
    Fin.val_succ, Fin.val_castSucc, zero_mul, zero_add, add_zero, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [← add_assoc, factor]; ring

private theorem extend_cost (ha : a ∈ Set.Ico (0 : ℝ) 1) (c : Fin m → ℝ) :
    (∑ i, |extend a c i|) ≤ (∑ j, |c j|) * ((1+a)/(1-a)) := by
  refine (sum_le_sum fun i _ => abs_sub
    (Fin.cases (motive := fun _ => ℝ) 0 (fun j => c j / (1-a)) i)
    (Fin.lastCases (motive := fun _ => ℝ) 0 (fun j => c j * a / (1-a)) i)).trans ?_
  rw [sum_add_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun i =>
    |Fin.lastCases (motive := fun _ => ℝ) 0 (fun j => c j * a / (1-a)) i|)]
  simp only [Fin.cases_zero, Fin.cases_succ, Fin.lastCases_castSucc, Fin.lastCases_last,
    abs_zero, zero_add, add_zero, ← sum_add_distrib, sum_mul, abs_mul, abs_div,
    abs_of_nonneg ha.1, abs_of_pos (sub_pos.mpr ha.2)]
  exact le_of_eq (sum_congr rfl fun j _ => by ring)

/-- One common set of coefficients, with total variation independent
of the data or the separation of the outer legs. -/
theorem coefficients (hr : Stable r) :
    ∃ c : Fin (r.length + 1) → ℝ, (∑ j, c j) = 1 ∧ (∑ j, |c j|) ≤ price r ∧
      ∀ (x : ℕ → ℝ) (n : ℕ), eliminate r x n = ∑ j, c j * x (n + j.val) := by
  induction r with
  | nil =>
    refine ⟨fun _ => 1, ?_, ?_, fun x n => ?_⟩ <;> simp [eliminate, price]
  | cons a r ih =>
    have ha := hr a List.mem_cons_self
    obtain ⟨c, hsum, hcost, h⟩ := ih fun b hb => hr b (List.mem_cons_of_mem _ hb)
    refine ⟨extend a c, ?_, (extend_cost ha c).trans
      (mul_le_mul_of_nonneg_right hcost (div_nonneg (add_nonneg zero_le_one ha.1)
        (sub_pos.mpr ha.2).le)), ?_⟩
    · have he := extend_apply (a := a) c (fun _ => 1) 0
      simpa only [factor, mul_one, div_self (sub_pos.mpr ha.2).ne', hsum] using! he
    · intro x n
      exact (h (factor a x) n).trans (extend_apply c x n).symm

/-- Both columns have the same short-distance limit `Z`. The known
geometric control of the one-step differences supplies both endpoint
errors of `Common` with the same polynomial, including repeated roots. -/
theorem common {x y : ℕ → ℝ} {U A : Fin (r.length+1) → ℝ → ℝ}
    {w : Fin (r.length+1) → ℝ} {D E q Z B H : ℝ}
    (hr : Stable r) (hq : q < 1) (hbudget : H / (1-q) ≤ E / 2)
    (hx : Tendsto x atTop (𝓝 Z)) (hy : Tendsto y atTop (𝓝 Z))
    (hex : Remainder r x H q) (hey : Remainder r y H q)
    (hU : ∀ j, x j.val = w j * U j 1) (hA : ∀ j, y j.val = w j * A j 1)
    (hB : 0 ≤ B) (hu : ∀ i ≤ r.length, |x i| ≤ B)
    (hD : price r * B ≤ D) (hZ : 2 ≤ D * |Z|) :
    ∃ c : Fin (r.length+1) → ℝ, (∑ j, c j) = 1 ∧
      Common (r.length+1) (fun j => c j * w j) U A D E Z := by
  obtain ⟨c, hs, hc, he⟩ := coefficients hr
  refine ⟨c, hs, hZ, ?_, ?_, ?_⟩
  · simp only [mul_assoc, ← hU, abs_mul]
    refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (hu j.val (Nat.le_of_lt_succ j.isLt)) (abs_nonneg (c j))).trans ?_
    rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right hc hB).trans hD
  · have ht := (constant hr hx hq hex).trans hbudget
    rw [he x 0] at ht
    simpa only [zero_add, hU, mul_assoc] using ht
  · have ht := (constant hr hy hq hey).trans hbudget
    rw [he y 0] at ht
    simpa only [zero_add, hA, mul_assoc] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Dyadic

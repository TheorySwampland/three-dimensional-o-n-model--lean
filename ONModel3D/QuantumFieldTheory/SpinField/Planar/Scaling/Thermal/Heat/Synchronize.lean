module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Stencil

/-! The two local columns can initially have different short-distance
polynomials. Concatenating their lists of roots gives a single polynomial
for the difference, retaining every multiplicity from both columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Dyadic

open Set

variable {r s : List ℝ} {a B E F q : ℝ} {x y : ℕ → ℝ}

theorem Stable.append (hr : Stable r) (hs : Stable s) : Stable (r ++ s) := by
  intro b hb
  exact (List.mem_append.mp hb).elim (hr b) (hs b)

theorem append (r s : List ℝ) (x : ℕ → ℝ) :
    eliminate (r ++ s) x = eliminate s (eliminate r x) := by
  induction r generalizing x with
  | nil => rfl
  | cons a r ih => exact ih (factor a x)

private theorem commute_factor (a : ℝ) (r : List ℝ) (x : ℕ → ℝ) :
    eliminate r (factor a x) = factor a (eliminate r x) := by
  induction r generalizing x with
  | nil => rfl
  | cons b r ih =>
    have h : factor b (factor a x) = factor a (factor b x) := by
      funext i
      simp only [factor]
      ring
    rw [eliminate, h, ih, eliminate]

theorem commute (r s : List ℝ) (x : ℕ → ℝ) :
    eliminate (r ++ s) x = eliminate (s ++ r) x := by
  rw [append, append]
  induction r generalizing x with
  | nil => rfl
  | cons a r ih => rw [eliminate, eliminate, ih, commute_factor]

theorem difference (r : List ℝ) (x y : ℕ → ℝ) :
    eliminate r (x-y) = eliminate r x - eliminate r y := by
  induction r generalizing x y with
  | nil => rfl
  | cons a r ih =>
    have he : factor a (x-y) = factor a x - factor a y := by
      funext i
      simp only [factor, Pi.sub_apply]
      ring
    rw [eliminate, he, ih, eliminate, eliminate]

private theorem next (ha : a ∈ Ico (0 : ℝ) 1) (hq : q ∈ Ico (0 : ℝ) 1)
    (hx : Remainder [] x E q) :
    Remainder [] (factor a x) ((1+a)/(1-a) * E) q := by
  intro i
  have hE : 0 ≤ E := (abs_nonneg _).trans (by simpa only [pow_zero, mul_one] using hx 0)
  have h₁ : |x (i+1+1) - x (i+1)| ≤ E * q^i :=
    (hx (i+1)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hq.1 hq.2.le (Nat.le_succ i)) hE)
  have h₂ : |x (i+1) - x i| ≤ E * q^i := hx i
  have h₃ := sub_pos.mpr ha.2
  simp only [eliminate, factor]
  rw [← sub_div, show x (i+1+1) - a * x (i+1) - (x (i+1) - a * x i) =
    (x (i+1+1) - x (i+1)) - a * (x (i+1) - x i) by ring, abs_div, abs_of_pos h₃]
  refine le_trans (b := (E * q^i + a * (E * q^i)) / (1-a)) ?_ (by exact le_of_eq (by ring))
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add h₁ ?_)) h₃.le
  rw [abs_mul, abs_of_nonneg ha.1]
  exact mul_le_mul_of_nonneg_left h₂ ha.1

private theorem propagate (hr : Stable r) (hq : q ∈ Ico (0 : ℝ) 1)
    (hx : Remainder [] x E q) : Remainder r x (price r * E) q := by
  induction r generalizing x E with
  | nil => simpa only [price, one_mul]
  | cons a r ih =>
    rw [price, mul_assoc]
    exact ih (fun b hb => hr b (List.mem_cons_of_mem _ hb)) (next (hr a List.mem_cons_self) hq hx)

theorem Remainder.append (hx : Remainder r x E q) (hs : Stable s) (hq : q ∈ Ico (0 : ℝ) 1) :
    Remainder (r ++ s) x (price s * E) q := by
  simp only [Remainder, Dyadic.append]
  exact propagate (x := eliminate r x) hs hq hx

/-- Subtract normalized and unnormalized columns after synchronizing
the two polynomials. Only the two fixed prices multiply the errors. -/
theorem simultaneous (hr : Stable r) (hs : Stable s) (hq : q ∈ Ico (0 : ℝ) 1)
    (hx : Remainder r x E q) (hy : Remainder s y F q) :
    Remainder (r ++ s) (x-y) (price s * E + price r * F) q := by
  intro i
  rw [difference, Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm, add_mul]
  have hy' := hy.append hr hq i
  rw [commute s r] at hy'
  exact (abs_sub _ _).trans (add_le_add (hx.append hs hq i) hy')

theorem difference_bound (hr : Stable r) (hs : Stable s) (hq : q ∈ Ico (0 : ℝ) 1)
    (hx : Remainder r x E q) (hy : Remainder s y F q)
    (hb : ∀ i ≤ r.length + s.length, |x i - y i| ≤ B) (n : ℕ) :
    |x n - y n| ≤ price (r ++ s) * B + (price s * E + price r * F) / (1-q) :=
  stable (hr.append hs) hq (simultaneous hr hs hq hx hy)
    (by simpa only [List.length_append, Pi.sub_apply]) n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Dyadic

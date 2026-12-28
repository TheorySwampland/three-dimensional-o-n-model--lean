module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.GridProduct

/-!
# Stability under approximate grid data and one cutting parameter

At a center with a tied projection we move a whole side of a cut by
one displacement parameter. The interpolation at zero uses only shifts
between half and twice a prescribed physical length.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart

open Critical Metric Finset Function


variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {a : Spacing} {s t R M C E B q : ℝ} {m : ℕ} {F G : (ι → ℂ) → ℂ} {z : ι → ℂ}

/-- Passing through an approximation on the full lattice grid. -/
theorem error_of_approximation (hm : 0 < m) (h : (m : ℝ) * a.val ≤ s)
    (hE : 0 ≤ E) (hFG : ∀ y, (∀ i, y i ∈ Grid a s) → ‖F y - G y‖ ≤ E)
    (hz : ∀ i, z i ∈ Grid a s) (hG : ‖regular a s m G z - G z‖ ≤ B) :
    ‖regular a s m F z - F z‖ ≤ 2 * E * dimensionCost ι ^ m + B := by
  have hb := regular_bound hm h hE (F := fun y => F y - G y) hFG (fun i => (hz i).2)
  rw [← regular_sub] at hb
  have hle := le_mul_of_one_le_left hE (one_le_pow₀ (one_le_dimensionCost ι) (n := m))
  rw [show regular a s m F z - F z =
    (regular a s m F z - regular a s m G z - (F z - G z)) + (regular a s m G z - G z) by abel]
  refine (norm_add_le _ _).trans (add_le_add ?_ hG)
  exact (norm_sub_le _ _).trans ((add_le_add hb ((hFG z hz).trans hle)).trans_eq (by ring))

/-- Approximation by bounded coordinate sections, with the same
exponential rate for the section errors and the relative grid size. -/
theorem Sections.error_of_approximation (hG : Sections a s R M G)
    (hR : 0 < R) (hM : 0 ≤ M) (hC : 0 ≤ C) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (hs : s ≤ q * R)
    (hm : 0 < m) (h : (m : ℝ) * a.val ≤ s)
    (hFG : ∀ y, (∀ i, y i ∈ Grid a s) → ‖F y - G y‖ ≤ C * q ^ m)
    (hz : ∀ i, z i ∈ Grid a s) :
    ‖regular a s m F z - F z‖ ≤
      (2 * C + Fintype.card ι * (4 * M)) * (dimensionCost ι * q) ^ m := by
  have hb := hG.error hR hM hq hq' hs hm h hz
  exact (Chart.error_of_approximation hm h (by positivity) hFG hz hb).trans_eq
    (by rw [mul_pow]; ring)

omit [Fintype ι] in
private theorem product_sum (m : ℕ) (u d : ι → ℝ) (l : List ι) (w : ℕ → ℂ)
    (J : ℕ → (ι → ℂ) → ℂ) (z : ι → ℂ) :
    product m u d l (fun y => ∑ j ∈ range (m + 1), w j * J j y) z =
      ∑ j ∈ range (m + 1), w j * product m u d l (J j) z := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih =>
    simp only [product, interpolate, ih, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem regular_sum_error (m : ℕ) (w : ℕ → ℂ) (J : ℕ → (ι → ℂ) → ℂ)
    (hB : 0 ≤ B) (hw : (∑ j ∈ range (m + 1), ‖w j‖) ≤ cost ^ m)
    (hJ : ∀ j ≤ m, ‖regular a s m (J j) z - J j z‖ ≤ B) :
    ‖regular a s m (fun y => ∑ j ∈ range (m + 1), w j * J j y) z -
      ∑ j ∈ range (m + 1), w j * J j z‖ ≤ cost ^ m * B := by
  unfold regular
  rw [product_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw hB)
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (hJ j (Nat.le_of_lt_succ (mem_range.mp hj))) (norm_nonneg _)

theorem shifted_weights (hm : 0 < m) (h : (m : ℝ) * a.val ≤ t) :
    (∑ j ∈ range (m + 1), ‖weight m (m * stride a t m) (stride a t m) 0 j‖) ≤ cost ^ m := by
  apply weights_le hm h
  intro j hj
  obtain ⟨p, he, hl, hu⟩ := shifted_node_bounds hm h hj
  have ht := (mul_pos (by exact_mod_cast hm : 0 < (m : ℝ)) a.property).trans_le h
  rw [zero_sub, norm_neg, he, norm_scaled, abs_of_nonneg ((half_pos ht).le.trans hl)]
  exact hu

/-- The cut disk supplies the extension across one more tied projection.
Only a grid in the remaining variables is needed. -/
theorem extrapolate_error {J : ℤ → (ι → ℂ) → ℂ}
    (hR : 0 < R) (hM : 0 ≤ M) (hC : 0 ≤ C) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (ht : 2 * t ≤ q * R) (hm : 0 < m) (h : (m : ℝ) * a.val ≤ s) (hst : s ≤ t)
    (hF : ∀ y : ι → ℂ, (∀ i, y i ∈ Grid a s) → ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H (ball 0 (2 * R)) ∧ (∀ w ∈ ball 0 (2 * R), ‖H w‖ ≤ M) ∧
      H 0 = F y ∧ ∀ p : ℤ, (p : ℝ) * a.val ∈ Set.Icc (t / 2) (2 * t) →
        H (scaled a p) = J p y)
    (hz : ∀ i, z i ∈ Grid a s)
    (hJ : ∀ p : ℤ, (p : ℝ) * a.val ∈ Set.Icc (t / 2) (2 * t) →
      ‖regular a s m (J p) z - J p z‖ ≤ C * q ^ m) :
    ‖regular a s m F z - F z‖ ≤ (8 * M + C) * (dimensionCost ι * cost * q) ^ m := by
  have hm' := h.trans hst
  have ht' := (mul_pos (by exact_mod_cast hm : 0 < (m : ℝ)) a.property).trans_le hm'
  let d := stride a t m
  let u := m * d
  let w := weight m u d 0
  let p := fun j => index a (node u d j)
  have hp (j : ℕ) (hj : j ≤ m) : node u d j = scaled a (p j) ∧
      (p j : ℝ) * a.val ∈ Set.Icc (t / 2) (2 * t) := by
    obtain ⟨b, hb, hb'⟩ := shifted_node_bounds hm hm' hj
    change node u d j = scaled a b at hb
    simp only [p, hb, index_scaled]
    exact ⟨trivial, hb'⟩
  let G := fun y => ∑ j ∈ range (m + 1), w j * J (p j) y
  have hc : 0 < cost := zero_lt_one.trans_le one_le_cost
  have hw := shifted_weights hm hm'
  have hFG (y : ι → ℂ) (hy : ∀ i, y i ∈ Grid a s) :
      ‖F y - G y‖ ≤ cost ^ m * (4 * M * q ^ m) := by
    obtain ⟨H, hd, hb, he, hH⟩ := hF y hy
    have hG : G y = interpolate m u d H 0 := by
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨h1, h2⟩ := hp j (Nat.le_of_lt_succ (mem_range.mp hj))
      exact congrArg (w j * ·) ((hH _ h2).symm.trans (congrArg H h1.symm))
    rw [hG, ← he, norm_sub_rev]
    refine interpolation_error hR hM hq hq' hd hb (one_le_pow₀ one_le_cost)
      (stride_bounds hm hm').1 ?_ (by rw [norm_zero]; positivity) hw
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hp j hj
    rw [h1, norm_scaled, abs_of_nonneg ((half_pos ht').le.trans h2)]
    exact h3.trans ht
  have hG := regular_sum_error (a := a) (s := s) (z := z) m w (fun j => J (p j))
    (B := C * q ^ m) (by positivity) hw (fun j hj => hJ _ (hp j hj).2)
  have hD := one_le_pow₀ (one_le_dimensionCost ι) (n := m)
  have hle := le_mul_of_one_le_left (by positivity : 0 ≤ cost ^ m * (C * q ^ m)) hD
  refine (error_of_approximation hm h (by positivity) hFG hz (hG.trans hle)).trans_eq ?_
  rw [mul_pow, mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart
end

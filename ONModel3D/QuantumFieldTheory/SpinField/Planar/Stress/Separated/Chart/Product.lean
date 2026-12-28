module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.Series

/-!
# Tensor product interpolation on a finite set of coordinates

Interpolation uses an arithmetic progression in each coordinate. All
coordinates are eventually replaced by lattice nodes, so the resulting
function is holomorphic even when the input is only given on the grid.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart

open Finset Polynomial Function

variable {ι : Type} [DecidableEq ι] {m : ℕ} {u d : ι → ℝ}
    {F G : (ι → ℂ) → ℂ}

/-- Apply the interpolation operators successively. -/
def product (m : ℕ) (u d : ι → ℝ) : List ι → ((ι → ℂ) → ℂ) → (ι → ℂ) → ℂ
  | [], F => F
  | i :: l, F => fun z =>
    interpolate m (u i) (d i) (fun w => product m u d l F (update z i w)) (z i)

theorem product_sub (m : ℕ) (u d : ι → ℝ) (l : List ι) (F G : (ι → ℂ) → ℂ) (z : ι → ℂ) :
    product m u d l F z - product m u d l G z = product m u d l (fun x => F x - G x) z := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih => simp only [product, interpolate_sub, ih]

/-- Polynomial degree in a single coordinate, without constraints on the others. -/
def PolynomialIn (m : ℕ) (F : (ι → ℂ) → ℂ) (i : ι) : Prop :=
  ∀ z : ι → ℂ, ∃ P : ℂ[X], P.natDegree ≤ m ∧ ∀ w, P.eval w = F (update z i w)

theorem PolynomialIn.mono {n : ℕ} {i : ι} (h : PolynomialIn m F i) (hm : m ≤ n) :
    PolynomialIn n F i := by
  intro z
  obtain ⟨P, hP, he⟩ := h z
  exact ⟨P, hP.trans hm, he⟩

theorem polynomialIn_product (F : (ι → ℂ) → ℂ) (m : ℕ) (u : ι → ℝ)
    (hd : ∀ i, 0 < d i) {i : ι} {l : List ι} (hi : i ∈ l) :
    PolynomialIn m (product m u d l F) i := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    intro z
    by_cases hij : i = j
    · subst j
      let v := fun k => product m u d l F (update z i (node (u i) (d i) k))
      refine ⟨Lagrange.interpolate (range (m + 1)) (node (u i) (d i)) v, ?_, ?_⟩
      · rw [Lagrange.interpolate_apply]
        refine natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_le _ _).trans ?_
        rw [Lagrange.natDegree_basis (node_injective _ (hd i)).injOn hk, card_range]
        exact le_rfl
      · intro w
        simp only [product, interpolate_eq, update_idem, update_self]
        rfl
    have hi' := (List.mem_cons.mp hi).resolve_left hij
    choose P hp he using fun k => ih hi' (update z j (node (u j) (d j) k))
    refine ⟨∑ k ∈ range (m + 1), C (weight m (u j) (d j) (z j) k) * P k, ?_, ?_⟩
    · exact natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_C_mul_le _ _).trans (hp k)
    intro w
    simp only [eval_finsetSum, eval_mul, eval_C, he, product, interpolate, update_of_ne (Ne.symm hij),
      update_comm hij]

theorem product_reproduce (u : ι → ℝ) (hd : ∀ i, 0 < d i) {l : List ι}
    (hp : ∀ i ∈ l, PolynomialIn m F i) (z : ι → ℂ) : product m u d l F z = F z := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨P, hP, he⟩ := hp i (List.mem_cons_self ..) z
    have ht := ih (fun j hj => hp j (List.mem_cons_of_mem i hj))
    simp only [product, ht, ← he]
    rw [interpolate_poly (u i) (hd i) hP, he, update_eq_self]

private theorem differentiable_product_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : ℕ) (u d : ι → ℝ) (F : (ι → ℂ) → ℂ) (l : List ι)
    (g : E → ι → ℂ) (hd : ∀ i, Differentiable ℂ (fun x => g x i))
    (hc : ∀ i ∉ l, ∀ x, g x i = g 0 i) :
    Differentiable ℂ (fun x => product m u d l F (g x)) := by
  induction l generalizing g with
  | nil =>
    have he : g = fun _ => g 0 := funext fun x => funext fun i => hc i List.not_mem_nil x
    rw [he]
    exact differentiable_const _
  | cons i l ih =>
    simp only [product, interpolate]
    refine Differentiable.fun_sum fun j _ => Differentiable.fun_mul ?_ ?_
    · exact (Lagrange.basis (range (m + 1)) (node (u i) (d i)) j).differentiable.comp (hd i)
    refine ih (fun x => update (g x) i (node (u i) (d i) j)) ?_ ?_
    · intro k
      by_cases hki : k = i
      · subst k
        simp only [update_self]
        exact differentiable_const _
      · simpa only [update_of_ne hki] using hd k
    intro k hk x
    by_cases hki : k = i
    · subst k
      simp
    simp only [update_of_ne hki]
    exact hc k (by simp [hki, hk]) x

/-- Once all coordinates have been interpolated, the result is entire. -/
theorem differentiable_product [Fintype ι] (m : ℕ) (u d : ι → ℝ) (F : (ι → ℂ) → ℂ) :
    Differentiable ℂ (product m u d univ.toList F) :=
  differentiable_product_comp m u d F univ.toList id
    (fun i => differentiable_apply i) (by simp)

variable {B E : ℝ} {S : ι → Set ℂ}

/-- A tensor product of interpolation operators costs at most the product
of the univariate operator norms. -/
theorem product_bound (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hn : ∀ i j, j ≤ m → node (u i) (d i) j ∈ S i)
    (hF : ∀ y : ι → ℂ, (∀ i, y i ∈ S i) → ‖F y‖ ≤ E)
    {l : List ι} (hl : l.Nodup) {z : ι → ℂ}
    (hw : ∀ i ∈ l, (∑ j ∈ range (m + 1), ‖weight m (u i) (d i) (z i) j‖) ≤ B)
    (hz : ∀ i ∉ l, z i ∈ S i) :
    ‖product m u d l F z‖ ≤ B ^ l.length * E := by
  induction l generalizing z with
  | nil =>
    simpa only [product, List.length_nil, pow_zero, one_mul] using hF z (fun i => hz i List.not_mem_nil)
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    rw [product, List.length_cons, pow_succ', mul_assoc]
    refine interpolate_bound (hw i (List.mem_cons_self ..)) (by positivity) fun j hj => ?_
    apply ih hl
    · intro k hk
      have hki : k ≠ i := by rintro rfl; exact hi hk
      rw [update_of_ne hki]
      exact hw k (List.mem_cons_of_mem i hk)
    intro k hk
    by_cases hki : k = i
    · subst k
      rw [update_self]
      exact hn i j hj
    rw [update_of_ne hki]
    exact hz k (by simp [hki, hk])

/-- Telescoping the interpolation in the different coordinates costs only
the product of the operator norms and one error per coordinate. -/
theorem product_error (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hn : ∀ i j, j ≤ m → node (u i) (d i) j ∈ S i)
    (hw : ∀ i w, w ∈ S i →
      (∑ j ∈ range (m + 1), ‖weight m (u i) (d i) w j‖) ≤ B)
    (he : ∀ y : ι → ℂ, (∀ i, y i ∈ S i) → ∀ i,
      ‖interpolate m (u i) (d i) (fun w => F (update y i w)) (y i) - F y‖ ≤ B * E)
    (l : List ι) {z : ι → ℂ} (hz : ∀ i, z i ∈ S i) :
    ‖product m u d l F z - F z‖ ≤ l.length * B ^ l.length * E := by
  induction l generalizing z with
  | nil => simp [product]
  | cons i l ih =>
    rw [product]
    have hB0 : 0 ≤ B := zero_le_one.trans hB
    apply (norm_sub_le_norm_sub_add_norm_sub _
      (interpolate m (u i) (d i) (fun w => F (update z i w)) (z i)) _).trans
    rw [interpolate_sub]
    refine (add_le_add (interpolate_bound (E := l.length * B ^ l.length * E)
      (hw i _ (hz i)) (by positivity) ?_) (he z hz i)).trans ?_
    · intro j hj
      refine ih ?_
      intro k
      by_cases hki : k = i
      · subst k
        rw [update_self]
        exact hn i j hj
      rw [update_of_ne hki]
      exact hz k
    · have hle := mul_le_mul_of_nonneg_left (one_le_pow₀ hB (n := l.length))
        (mul_nonneg hB0 hE)
      rw [List.length_cons, Nat.cast_add, Nat.cast_one, pow_succ']
      linarith only [hle]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart
end

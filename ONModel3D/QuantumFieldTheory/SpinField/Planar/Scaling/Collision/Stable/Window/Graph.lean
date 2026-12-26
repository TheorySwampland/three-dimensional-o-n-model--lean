module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source.Mean
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Stable.Graph

/-!
# Stability of first-order factors with window labels

A nonnegative window determines a causal direction for either sign of
the planar spin. A fixed label has constant term zero, and a generating
factor has constant term one. The closed inequality of Chain.slopes_causal
therefore applies to both kinds of factor in a single list.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable

open MeasureTheory (integral_add integral_const_mul)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram.Decay
open StatisticalMechanics.LeeYang (Axis causal signal prior partition)
open StatisticalMechanics.LayerBridge.Capacity (exchange)
open Graph.Source (average average_const_mul average_labels integrable_weighted)
open Chain (signed slopes slopes_causal continuous_slopes)
open scoped ComplexConjugate

variable {I E : Type} {N : ℕ+} {i j : Fin N} {u v : E → I} {J : E → ℝ}

private def direction (i j : Fin N) (s : Bool) (x : I → ℝ) : Axis I N → ℝ :=
  Product.ray i j (if s then 1 else -1) x

private theorem causal_direction (hij : i ≠ j) (s : Bool) {x : I → ℝ} (hx : 0 ≤ x) :
    direction i j s x ∈ causal I i :=
  Product.ray_causal hij hx (by cases s <;> simp)

private def factors (i j : Fin N) (l : List (Factor (I → ℝ))) (p n : List (I → ℝ)) :
    List (ℝ × ℂ × (Axis I N → ℝ)) :=
  (l.map fun a => (1, Complex.I * a.1, direction i j a.2.1 a.2.2)) ++
    (p.map fun x => (0, Complex.I, direction i j true x)) ++
    (n.map fun x => (0, Complex.I, direction i j false x))

private theorem causal_factors (hij : i ≠ j) {l : List (Factor (I → ℝ))}
    {p n : List (I → ℝ)} (hl : Allowed (0 ≤ ·) l) (hp : Good (0 ≤ ·) p) (hn : Good (0 ≤ ·) n) :
    ∀ a ∈ factors i j l p n, 0 ≤ a.1 ∧ 0 ≤ a.2.1.im ∧ a.2.2 ∈ causal I i := by
  intro a ha
  simp only [factors, List.mem_append] at ha
  rcases ha with (ha | ha) | ha
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact ⟨zero_le_one, (Complex.I_mul_im _).symm ▸ (hl b hb).1,
      causal_direction hij _ (hl b hb).2⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact ⟨le_rfl, zero_le_one, causal_direction hij _ (hp x hx)⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact ⟨le_rfl, zero_le_one, causal_direction hij _ (hn x hx)⟩

variable [Fintype I]

private theorem signal_direction (hij : i ≠ j) (s : Bool) (x : I → ℝ) (σ : I → Spin N) :
    signal i (direction i j s x) σ = -Complex.I * signed s (Product.value i j x σ) := by
  cases s
  · exact Product.signal_minus hij x σ
  · exact Product.signal_plus hij x σ

private theorem cancel_phase (a z : ℂ) :
    Complex.I * a * (-Complex.I * z) = a * z := by
  rw [mul_mul_mul_comm, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

private theorem cancel_one (z : ℂ) : Complex.I * (-Complex.I * z) = z := by
  rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

private def row (i j : Fin N) (l : List (Factor (I → ℝ))) (p n : List (I → ℝ)) :=
  slopes i (factors i j l p n)

private theorem row_eq (hij : i ≠ j) (l : List (Factor (I → ℝ))) (p n : List (I → ℝ))
    (σ : I → Spin N) :
    row i j l p n σ =
      (l.map fun a => 1 + a.1 * signed a.2.1 (Product.value i j a.2.2 σ)).prod *
        Product.labels i j p n σ := by
  simp only [row, factors, slopes, List.map_append, List.prod_append, List.map_map,
    Function.comp_def, signal_direction hij, cancel_phase, cancel_one, Complex.ofReal_one,
    Complex.ofReal_zero, zero_add, Product.labels, Multiset.map_coe, Multiset.prod_coe]
  rw [mul_assoc]
  rfl

private theorem row_left (hij : i ≠ j) (l : List (Factor (I → ℝ))) (p n : List (I → ℝ))
    (x : I → ℝ) :
    row i j l (x :: p) n = fun σ => row i j l p n σ * Product.value i j x σ := by
  funext σ
  simp only [row_eq hij, Product.labels, Multiset.map_coe, Multiset.prod_coe, List.map_cons,
    List.prod_cons]
  ring

private theorem row_right (hij : i ≠ j) (l : List (Factor (I → ℝ))) (p n : List (I → ℝ))
    (x : I → ℝ) :
    row i j l p (x :: n) = fun σ => row i j l p n σ * conj (Product.value i j x σ) := by
  funext σ
  simp only [row_eq hij, Product.labels, Multiset.map_coe, Multiset.prod_coe, List.map_cons,
    List.prod_cons]
  ring

variable [Fintype E]

private theorem average_add {F G : (I → Spin N) → ℂ} (hF : Continuous F) (hG : Continuous G) :
    average u v J (fun σ => F σ + G σ) = average u v J F + average u v J G := by
  simp only [average, add_mul]
  rw [integral_add (integrable_weighted hF) (integrable_weighted hG), add_div]

/-- The recursively defined polynomial equals a single weighted product
integral. The conversion to real coefficients uses coordinate reflection. -/
private theorem row_average (hij : i ≠ j) (l : List (Factor (I → ℝ))) (p n : List (I → ℝ)) :
    gen (fun p n => (Product.table u v J i j p n : ℂ)) l p n = average u v J (row i j l p n) := by
  induction l generalizing p n with
  | nil =>
    have h : row i j [] p n = Product.labels i j p n := by
      funext σ
      simp only [row_eq hij, List.map_nil, List.prod_nil, one_mul]
    rw [gen, h, average_labels hij]
  | cons a l ih =>
    obtain ⟨a, s, x⟩ := a
    have hc (p n : List (I → ℝ)) : Continuous (row i j l p n) := continuous_slopes _ _
    cases s
    · rw [gen, ih, ih, ← average_const_mul, ← average_add (G := fun σ => a * row i j l p
        (x :: n) σ) (hc p n) (continuous_const.mul (hc p (x :: n)))]
      apply congrArg (average u v J)
      funext σ
      rw [row_right hij]
      simp only [row_eq hij, List.map_cons, List.prod_cons, signed, Bool.false_eq_true, ite_false]
      ring
    · rw [gen, ih, ih, ← average_const_mul, ← average_add (G := fun σ => a * row i j l
        (x :: p) n σ) (hc p n) (continuous_const.mul (hc (x :: p) n))]
      apply congrArg (average u v J)
      funext σ
      rw [row_left hij]
      simp only [row_eq hij, List.map_cons, List.prod_cons, signed, ite_true]
      ring

variable [Nonempty I]

private theorem extra (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e)
    {l : List (Factor (I → ℝ))} {p n : List (I → ℝ)}
    (hl : Allowed (0 ≤ ·) l) (hp : Good (0 ≤ ·) p) (hn : Good (0 ≤ ·) n)
    (s : Bool) {x : I → ℝ} (hx : 0 ≤ x) :
    0 ≤ (average u v J (fun σ => row i j l p n σ * signed s (Product.value i j x σ)) *
      conj (average u v J (row i j l p n))).re := by
  have h := slopes_causal (Product.admits_exchange i u v hJ) (causal_direction hij s hx)
    (causal_factors hij hl hp hn)
  have he (σ : I → Spin N) :
      slopes i (factors i j l p n) σ *
        (signal i (direction i j s x) σ * (Real.exp (exchange u v J σ) : ℂ)) =
      -Complex.I * (row i j l p n σ * signed s (Product.value i j x σ) *
        (Real.exp (exchange u v J σ) : ℂ)) := by
    rw [signal_direction hij, row]
    ring
  simp only [he] at h
  rw [integral_const_mul, mul_assoc] at h
  simp only [neg_mul, Complex.neg_im, Complex.I_mul_im, Left.neg_nonpos_iff] at h
  rw [average, average, map_div₀, Complex.conj_ofReal, div_mul_div_comm,
    ← Complex.ofReal_mul, Complex.div_ofReal_re]
  exact div_nonneg h (mul_self_nonneg _)

/-- Complex first-order factors and fixed positive and negative windows on a
finite ferromagnetic graph. Each window may involve all vertices. -/
theorem graph_window (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) :
    HalfPlane (fun f : I → ℝ => 0 ≤ f) (fun p n => (Product.table u v J i j p n : ℂ)) := by
  intro l p n hl hp hn x hx
  simp only [row_average hij, row_left hij, row_right hij]
  exact ⟨extra hij hJ hl hp hn true hx, extra hij hJ hl hp hn false hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable
end

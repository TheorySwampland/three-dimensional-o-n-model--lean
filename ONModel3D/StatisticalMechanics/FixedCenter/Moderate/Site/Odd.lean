module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site.Heap

/-! The averaged one-site weight against its mass and its lean to the field,
moderate.md, section 4. The sign of the neighbour has a nonnegative mean for every
even reading of its other data, by the first Griffiths inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge
open Large.Sign (flip unit unit_eq isometry flip_hidden flip_other Blind)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {a b : Fin N}
  (β : ℝ) (p : Site →+ T) (s h : ℝ) (x : T) (hab : a ≠ b) (R : Finset (Vertex T))
  (σ : Vertex T → Spin N)

/-- The partition function without the pendant at `x`. -/
def mass : ℝ := ∫ τ, Real.exp (rest β p a b s h x τ) ∂sliceLaw hab R σ

/-- The unnormalized mean of the neighbour along the field. -/
def lean : ℝ :=
  ∫ τ, (τ (.inl x)).val a * Real.exp (rest β p a b s h x τ) ∂sliceLaw hab R σ

theorem mass_pos : 0 < mass β p s h x hab R σ :=
  integral_exp_pos (slice_integrable hab R σ (continuous_rest β p a b s h x).rexp)

variable {β s h}

theorem heap_bounds (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1) (t : Spin N) :
    Real.exp (-2) * mass β p s h x hab R σ ≤ heap β p s h x hab R σ t ∧
      heap β p s h x hab R σ t ≤ Real.exp 3 * mass β p s h x hab R σ := by
  have hw := continuous_rest β p a b s h x
  have hi := slice_integrable hab R σ hw.rexp
  have hj := slice_integrable hab R σ (hw.rexp.mul (Continuous.rexp (continuous_tilt
    (a := a) (b := b) s h (continuous_apply (Sum.inl x)) (continuous_const (y := t)))))
  have hb (τ : Vertex T → Spin N) := tilt_bounds hab hs hs1 hh hh1 (τ (.inl x)) t
  rw [mass, heap, ← integral_const_mul, ← integral_const_mul]
  constructor
  · refine integral_mono (hi.const_mul _) hj fun τ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hb τ).1) (Real.exp_pos _).le
  · refine integral_mono hj (hi.const_mul _) fun τ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hb τ).2) (Real.exp_pos _).le

omit [AddCommGroup T] [Fintype T] [DecidableEq T] in
theorem strength_nonneg (hβ : 0 ≤ β) (e : Bond T) : 0 ≤ strength β e := by
  rcases e with e | e
  · exact hβ
  · exact zero_le_one

/-- Readings of the neighbour with the sign of its coordinate along the field. -/
theorem integral_rest_nonneg (hβ : 0 ≤ β) (hh : 0 ≤ h) {G : Spin N → ℝ} (hG : Continuous G)
    (hs : ∀ (u : ℤˣ) r, G (rotateSpin (isometry a u) r) = unit u * G r)
    (hp : ∀ r : Spin N, 0 ≤ r.val a → 0 ≤ G r) :
    0 ≤ ∫ τ, G (τ (.inl x)) * Real.exp (rest β p a b s h x τ) ∂sliceLaw hab R σ := by
  refine integral_signed_nonneg hab R σ (fun e => ?_) (fun i => ?_) (fun ε τ => ?_)
    (continuous_others a b s x) (.inl x) (hG.comp (continuous_apply (Sum.inl x)))
    (fun ε τ => ?_) fun τ => hp _
  · rw [Function.update_apply]
    split_ifs
    · exact le_rfl
    · exact strength_nonneg hβ e
  · rw [Function.update_apply]
    split_ifs
    · exact le_rfl
    · rcases i with i | i
      · exact le_rfl
      · exact hh
  · rw [others, others]
    refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
    rw [planar, planar, flip_hidden, flip_other _ _ _ hab.symm, mul_pow, Large.Sign.unit_sq,
      one_mul]
  · rw [Large.Sign.flip_eq]
    exact hs _ _

theorem lean_nonneg (hβ : 0 ≤ β) (hh : 0 ≤ h) : 0 ≤ lean β p s h x hab R σ :=
  integral_rest_nonneg p x hab R σ hβ hh (G := fun r => r.val a) (continuous_spin a)
    (fun u r => by
      change isometry a u r.val a = _
      simp [Large.Sign.isometry_apply]) fun _ hr => hr

theorem cross_rotate (u : ℤˣ) (r t : Spin N) :
    cross a b s (rotateSpin (isometry a u) r) t = cross a b s r t := by
  have h1 : (rotateSpin (isometry a u) r).val a = unit u * r.val a := by
    change isometry a u r.val a = _
    simp [Large.Sign.isometry_apply]
  rw [cross, cross, inner_rotate, h1]
  ring

theorem sinh_unit (u : ℤˣ) (y : ℝ) : Real.sinh (unit u * y) = unit u * Real.sinh y := by
  rcases unit_eq u with hu | hu <;> simp [hu]

/-- The neighbour part of the odd weight at `t`. -/
def near (a b : Fin N) (s h : ℝ) (t r : Spin N) : ℝ := Real.exp (cross a b s r t) *
  (Real.cosh (h * t.val a) * (t.val a * Real.sinh (r.val a * t.val a)))

/-- The field part of the odd weight at `t`. -/
def direct (a b : Fin N) (s h : ℝ) (t r : Spin N) : ℝ := Real.exp (cross a b s r t) *
  (Real.cosh (r.val a * t.val a) * (t.val a * Real.sinh (h * t.val a)))

include hab in
theorem factor_bounds (hs : 0 ≤ s) (hs1 : s ≤ 1) {z : ℝ} (hz : |z| ≤ 1) (r t : Spin N) :
    Real.exp (-2) ≤ Real.exp (cross a b s r t) * Real.cosh z ∧
      Real.exp (cross a b s r t) * Real.cosh z ≤ Real.exp 4 := by
  have h1 := cross_bounds hab hs hs1 r t
  constructor
  · exact (Real.exp_le_exp.mpr h1.1).trans
      (le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_cosh z))
  · rw [show (4:ℝ) = 3 + 1 by norm_num, Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.mpr h1.2) (cosh_le_exp_one hz) (Real.cosh_pos z).le
      (Real.exp_pos _).le

theorem sandwich {c C e A B : ℝ} (hc : 0 ≤ c) (h1 : c ≤ A) (h2 : A ≤ C) (he : 0 ≤ e)
    (h3 : e ≤ B) (h4 : B ≤ Real.exp 1 * e) : c * e ≤ A * B ∧ A * B ≤ C * Real.exp 1 * e := by
  constructor
  · exact mul_le_mul h1 h3 he (hc.trans h1)
  · rw [mul_assoc]
    exact mul_le_mul h2 h4 (he.trans h3) ((hc.trans h1).trans h2)

include hab in
theorem near_bounds (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1) (r t : Spin N)
    (hr : 0 ≤ r.val a) : Real.exp (-2) * (r.val a * t.val a ^ 2) ≤ near a b s h t r ∧
      near a b s h t r ≤ Real.exp 5 * (r.val a * t.val a ^ 2) := by
  have h1 := factor_bounds hab hs hs1 (z := h * t.val a) (abs_le.mpr
    (mul_bounds ((abs_of_nonneg hh).trans_le hh1) (abs_spin_le t a))) r t
  have h2 := sinh_sandwich hr ((le_abs_self _).trans (abs_spin_le r a)) (abs_spin_le t a)
  have h3 := sandwich (Real.exp_pos (-2)).le h1.1 h1.2 (mul_nonneg hr (sq_nonneg (t.val a)))
    h2.1 h2.2
  rwa [← Real.exp_add, mul_assoc, show (4:ℝ) + 1 = 5 by norm_num] at h3

include hab in
theorem direct_bounds (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1) (r t : Spin N) :
    Real.exp (-2) * (h * t.val a ^ 2) ≤ direct a b s h t r ∧
      direct a b s h t r ≤ Real.exp 5 * (h * t.val a ^ 2) := by
  have h1 := factor_bounds hab hs hs1 (z := r.val a * t.val a)
    (abs_le.mpr (mul_bounds (abs_spin_le r a) (abs_spin_le t a))) r t
  have h2 := sinh_sandwich hh hh1 (abs_spin_le t a)
  have h3 := sandwich (Real.exp_pos (-2)).le h1.1 h1.2 (mul_nonneg hh (sq_nonneg (t.val a)))
    h2.1 h2.2
  rwa [← Real.exp_add, mul_assoc, show (4:ℝ) + 1 = 5 by norm_num] at h3

theorem near_rotate (u : ℤˣ) (r t : Spin N) :
    near a b s h t (rotateSpin (isometry a u) r) = unit u * near a b s h t r := by
  have h1 : (rotateSpin (isometry a u) r).val a = unit u * r.val a := by
    change isometry a u r.val a = _
    simp [Large.Sign.isometry_apply]
  rw [near, near, cross_rotate, h1, mul_assoc (unit u), sinh_unit]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site
end

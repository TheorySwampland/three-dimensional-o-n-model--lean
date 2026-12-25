module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site.Odd

/-! The mean of the field coordinate of an unread pendant with an even factor,
moderate.md, section 4. It is comparable to the integral of the squared coordinate, with
the lean of the neighbour and the field as a common factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge
open Large.Sign (unit isometry)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {a b : Fin N}
  {β : ℝ} (p : Site →+ T) {s h : ℝ} (x : T) (hab : a ≠ b) (R : Finset (Vertex T))
  (σ : Vertex T → Spin N)

theorem continuous_near (t : Spin N) : Continuous (near a b s h t) := by
  have hc : Continuous fun r : Spin N => cross a b s r t :=
    (((continuous_subtypeVal.inner (𝕜 := ℝ) continuous_const).sub
      ((continuous_spin a).mul continuous_const))).add continuous_const
  exact hc.rexp.mul (continuous_const.mul (continuous_const.mul
    (Real.continuous_sinh.comp ((continuous_spin a).mul continuous_const))))

theorem continuous_direct (t : Spin N) : Continuous (direct a b s h t) := by
  have hc : Continuous fun r : Spin N => cross a b s r t :=
    (((continuous_subtypeVal.inner (𝕜 := ℝ) continuous_const).sub
      ((continuous_spin a).mul continuous_const))).add continuous_const
  exact hc.rexp.mul ((Real.continuous_cosh.comp ((continuous_spin a).mul continuous_const)).mul
    continuous_const)

variable (β s h) in
/-- The lean of the neighbour together with the field. -/
def pull : ℝ := lean β p s h x hab R σ + h * mass β p s h x hab R σ

variable (β s h) in
/-- The odd part of the averaged weight, multiplied by the coordinate along the field. -/
def odd (t : Spin N) : ℝ :=
  t.val a * ((heap β p s h x hab R σ t - heap β p s h x hab R σ (reflect a t)) / 2)

theorem odd_eq (t : Spin N) : odd β p s h x hab R σ t =
    ∫ τ, near a b s h t (τ (.inl x)) * Real.exp (rest β p a b s h x τ) ∂sliceLaw hab R σ +
      ∫ τ, direct a b s h t (τ (.inl x)) * Real.exp (rest β p a b s h x τ) ∂sliceLaw hab R σ := by
  have hw := (continuous_rest β p a b s h x).rexp
  have hi (F : Spin N → ℝ) (hF : Continuous F) :
      Integrable (fun τ => F (τ (.inl x)) * Real.exp (rest β p a b s h x τ)) (sliceLaw hab R σ) :=
    slice_integrable hab R σ (Continuous.mul (hF.comp (continuous_apply (Sum.inl x))) hw)
  have hj (q : Spin N) : Integrable (fun τ => Real.exp (rest β p a b s h x τ) *
      Real.exp (tilt a b s h (τ (.inl x)) q)) (sliceLaw hab R σ) :=
    slice_integrable hab R σ (Continuous.mul hw (Continuous.rexp
      (continuous_tilt s h (continuous_apply (Sum.inl x)) continuous_const)))
  rw [← integral_add (hi _ (continuous_near t)) (hi _ (continuous_direct t)), odd, heap, heap,
    ← integral_sub (hj t) (hj _), ← integral_div, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  have h1 := exp_sub_reflect hab s h (τ (.inl x)) t
  simp only [near, direct]
  linear_combination Real.exp (rest β p a b s h x τ) * h1

theorem odd_bounds (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (t : Spin N) :
    Real.exp (-2) * pull β p s h x hab R σ * t.val a ^ 2 ≤ odd β p s h x hab R σ t ∧
      odd β p s h x hab R σ t ≤ Real.exp 5 * pull β p s h x hab R σ * t.val a ^ 2 := by
  have hw := (continuous_rest β p a b s h x).rexp
  have hi (F : Spin N → ℝ) (hF : Continuous F) :
      Integrable (fun τ => F (τ (.inl x)) * Real.exp (rest β p a b s h x τ)) (sliceLaw hab R σ) :=
    slice_integrable hab R σ (Continuous.mul (hF.comp (continuous_apply (Sum.inl x))) hw)
  have hm := slice_integrable hab R σ hw
  have ha : Continuous fun r : Spin N => r.val a := continuous_spin a
  have hr (u : ℤˣ) (r : Spin N) : (rotateSpin (isometry a u) r).val a = unit u * r.val a := by
    change isometry a u r.val a = _
    simp [Large.Sign.isometry_apply]
  have hl (c : ℝ) : ∫ τ, c * (τ (.inl x)).val a * Real.exp (rest β p a b s h x τ)
      ∂sliceLaw hab R σ = c * lean β p s h x hab R σ := by
    rw [lean, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun τ => mul_assoc _ _ _)
  have h1 := integral_rest_nonneg (β := β) (s := s) (h := h) p x hab R σ hβ hh
    (G := fun r => near a b s h t r - Real.exp (-2) * t.val a ^ 2 * r.val a)
    ((continuous_near t).sub (continuous_const.mul ha))
    (fun u r => by
      rw [near_rotate, hr]
      ring) fun r h0 => by
        have := (near_bounds hab hs hs1 hh hh1 r t h0).1
        linarith only [this]
  have h2 := integral_rest_nonneg (β := β) (s := s) (h := h) p x hab R σ hβ hh
    (G := fun r => Real.exp 5 * t.val a ^ 2 * r.val a - near a b s h t r)
    ((continuous_const.mul ha).sub (continuous_near t))
    (fun u r => by
      rw [near_rotate, hr]
      ring) fun r h0 => by
        have := (near_bounds hab hs hs1 hh hh1 r t h0).2
        linarith only [this]
  simp only [sub_mul] at h1 h2
  have hd (c : ℝ) := hi (fun r => c * r.val a) (continuous_const.mul ha)
  rw [integral_sub (hi _ (continuous_near t)) (hd _), hl] at h1
  rw [integral_sub (hd _) (hi _ (continuous_near t)), hl] at h2
  have h3 : Real.exp (-2) * (h * t.val a ^ 2) * mass β p s h x hab R σ ≤
      ∫ τ, direct a b s h t (τ (.inl x)) * Real.exp (rest β p a b s h x τ) ∂sliceLaw hab R σ := by
    rw [mass, ← integral_const_mul]
    exact integral_mono (hm.const_mul _) (hi _ (continuous_direct t)) fun τ =>
      mul_le_mul_of_nonneg_right (direct_bounds hab hs hs1 hh hh1 _ t).1 (Real.exp_pos _).le
  have h4 : ∫ τ, direct a b s h t (τ (.inl x)) * Real.exp (rest β p a b s h x τ)
      ∂sliceLaw hab R σ ≤ Real.exp 5 * (h * t.val a ^ 2) * mass β p s h x hab R σ := by
    rw [mass, ← integral_const_mul]
    exact integral_mono (hi _ (continuous_direct t)) (hm.const_mul _) fun τ =>
      mul_le_mul_of_nonneg_right (direct_bounds hab hs hs1 hh hh1 _ t).2 (Real.exp_pos _).le
  rw [odd_eq, pull]
  constructor <;> linarith only [h1, h2, h3, h4]

theorem continuous_odd : Continuous (odd β p s h x hab R σ) :=
  (continuous_spin a).mul (((continuous_heap β p s h x hab R σ).sub
    ((continuous_heap β p s h x hab R σ).comp (reflect a).continuous)).div_const _)

/-- An even factor against the coordinate along the field reads the odd part. -/
theorem integral_odd {φ : Spin N → ℝ} (hφ : Continuous φ) (hr : ∀ t, φ (reflect a t) = φ t) :
    ∫ t, t.val a * φ t * heap β p s h x hab R σ t ∂sphereLaw N =
      ∫ t, φ t * odd β p s h x hab R σ t ∂sphereLaw N := by
  have hc := continuous_heap β p s h x hab R σ
  have hi {F : Spin N → ℝ} (hF : Continuous F) : Integrable F (sphereLaw N) :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 : ∫ t, t.val a * φ t * heap β p s h x hab R σ t ∂sphereLaw N =
      ∫ t, -(t.val a * φ t * heap β p s h x hab R σ (reflect a t)) ∂sphereLaw N := by
    rw [← (rotateSpin_measurePreserving (isometry a (-1))).integral_comp
      (rotateSpin (isometry a (-1))).measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    change (reflect a t).val a * φ (reflect a t) * _ = _
    rw [reflect_self, hr]
    change _ * heap β p s h x hab R σ (reflect a t) = _
    ring
  have h2 : Integrable (fun t => t.val a * φ t * heap β p s h x hab R σ t) (sphereLaw N) :=
    hi (((continuous_spin a).mul hφ).mul hc)
  have h3 : Integrable (fun t => -(t.val a * φ t * heap β p s h x hab R σ (reflect a t)))
      (sphereLaw N) :=
    (hi (((continuous_spin a).mul hφ).mul (hc.comp (reflect a).continuous))).neg
  have h4 : ∫ t, φ t * odd β p s h x hab R σ t ∂sphereLaw N =
      (∫ t, t.val a * φ t * heap β p s h x hab R σ t ∂sphereLaw N) / 2 +
        (∫ t, -(t.val a * φ t * heap β p s h x hab R σ (reflect a t)) ∂sphereLaw N) / 2 := by
    rw [← integral_div, ← integral_div, ← integral_add (h2.div_const _) (h3.div_const _)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [odd]
    ring
  rw [h4, ← h1]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site
end

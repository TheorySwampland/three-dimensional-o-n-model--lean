module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site.Weight

/-! The means of an unread pendant with factors of one outer coordinate, moderate.md, last
paragraph of section 4. `X`, `W` and `Y` are the coordinates `a`, `b` and `c` of the
pendant at `x`, the set `R` of read sites does not contain it, and `σ` gives the readings.
The law of `Y` is compared with its law under the uniform spin, whose density is a multiple
of `(1 - y^2)^((N-3)/2)`. All constants are absolute. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site

open MeasureTheory LeeYang PhaseDiagram

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {a b c : Fin N}
  {β : ℝ} (p : Site →+ T) {s h : ℝ} (x : T) (hab : a ≠ b) {R : Finset (Vertex T)}
  (σ : Vertex T → Spin N) (hx : .inr x ∉ R) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs1 : s ≤ 1)

section Bound

variable (hh : 0 ≤ h) (hh1 : h ≤ 1)
include hx hβ hs hs1 hh hh1

/-- The predicted magnetization is at least a multiple of the field. -/
theorem level_lower : Real.exp (-5) * h / (N : ℕ) ≤
    look hab (pendantAction β p a b s h) (fun τ => (τ (.inr x)).val a) R σ :=
  gaze_lower p x hab σ hx hβ hs hs1 hh hh1

omit hβ in
/-- The law of `Y` has a density between two constants against its uniform law. -/
theorem density_bounds {ψ : ℝ → ℝ} (hψ : Continuous ψ) (h0 : ∀ y, 0 ≤ ψ y) :
    Real.exp (-5) * ∫ t, ψ (t.val c) ∂sphereLaw N ≤
        look hab (pendantAction β p a b s h) (fun τ => ψ ((τ (.inr x)).val c)) R σ ∧
      look hab (pendantAction β p a b s h) (fun τ => ψ ((τ (.inr x)).val c)) R σ ≤
        Real.exp 5 * ∫ t, ψ (t.val c) ∂sphereLaw N :=
  seen_bounds p x hab σ hx hs hs1 hh hh1 (hψ.comp (continuous_spin c)) fun _ => h0 _

/-- The mean of `X` given `Y` is comparable to `(1 - Y^2)` times the mean of `X`. -/
theorem level_bounds (hac : a ≠ c) {ψ : ℝ → ℝ} (hψ : Continuous ψ) (h0 : ∀ y, 0 ≤ ψ y) :
    Real.exp (-7) *
          look hab (pendantAction β p a b s h) (fun τ => (τ (.inr x)).val a) R σ *
        ∫ t, (1 - t.val c ^ 2) * ψ (t.val c) ∂sphereLaw N ≤
      look hab (pendantAction β p a b s h)
        (fun τ => (τ (.inr x)).val a * ψ ((τ (.inr x)).val c)) R σ ∧
    look hab (pendantAction β p a b s h)
        (fun τ => (τ (.inr x)).val a * ψ ((τ (.inr x)).val c)) R σ ≤
      Real.exp 8 *
          look hab (pendantAction β p a b s h) (fun τ => (τ (.inr x)).val a) R σ *
        ∫ t, (1 - t.val c ^ 2) * ψ (t.val c) ∂sphereLaw N :=
  first_bounds p x hab σ hx hβ hs hs1 hh hh1 hac hψ h0

/-- The equal charge part given `Y` is at least a multiple of the fourth power of the
mean of `X` given `Y`. -/
theorem split_bound (hca : c ≠ a) (hcb : c ≠ b) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (h0 : ∀ y, 0 ≤ ψ y) :
    Real.exp (-43) *
          look hab (pendantAction β p a b s h) (fun τ => (τ (.inr x)).val a) R σ ^ 4 *
        ∫ t, (1 - t.val c ^ 2) ^ 4 * ψ (t.val c) ∂sphereLaw N ≤
      look hab (pendantAction β p a b s h) (fun τ =>
        ((τ (.inr x)).val a ^ 2 - (τ (.inr x)).val b ^ 2) * ψ ((τ (.inr x)).val c)) R σ :=
  split_lower p x hab σ hx hβ hs hs1 hh hh1 hca hcb hψ h0

/-- Factors of `Y` can be replaced by their absolute values. -/
theorem abs_level_le (hac : a ≠ c) {φ ψ : ℝ → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hl : ∀ y, |y| ≤ 1 → |φ y| ≤ ψ y) :
    |look hab (pendantAction β p a b s h)
        (fun τ => (τ (.inr x)).val a * φ ((τ (.inr x)).val c)) R σ| ≤
      look hab (pendantAction β p a b s h)
        (fun τ => (τ (.inr x)).val a * ψ ((τ (.inr x)).val c)) R σ := by
  have hc := continuous_spin (N := N) c
  have h1 (t : Spin N) := abs_le.mp (hl (t.val c) (abs_spin_le t c))
  have h2 := seen_odd_mono (β := β) (s := s) (h := h) p x hab σ hx hβ hs hs1 hh hh1
    (φ := fun t => φ (t.val c)) (ψ := fun t => ψ (t.val c)) (hφ.comp hc)
    (reflect_outer hac φ) (hψ.comp hc) (reflect_outer hac ψ) fun t => (h1 t).2
  have h3 := seen_odd_mono (β := β) (s := s) (h := h) p x hab σ hx hβ hs hs1 hh hh1
    (φ := fun t => -ψ (t.val c)) (ψ := fun t => φ (t.val c)) (hψ.comp hc).neg
    (fun t => congrArg Neg.neg (reflect_outer hac ψ t)) (hφ.comp hc) (reflect_outer hac φ)
    fun t => (h1 t).1
  have h4 : seen β p s h x hab R σ (fun t => t.val a * -ψ (t.val c)) =
      -seen β p s h x hab R σ (fun t => t.val a * ψ (t.val c)) := by
    rw [← neg_one_mul, ← seen_const_mul β p s h x hab σ hx (-1) (F := fun t =>
      t.val a * ψ (t.val c)) ((continuous_spin a).mul (hψ.comp hc))]
    refine congrArg (seen β p s h x hab R σ) (funext fun t => ?_)
    ring
  rw [h4] at h3
  exact abs_le.mpr ⟨h3, h2⟩

/-- The prediction of `X Y` is at most the prediction of `X`. -/
theorem abs_cross_le (hac : a ≠ c) :
    |look hab (pendantAction β p a b s h)
        (fun τ => (τ (.inr x)).val a * (τ (.inr x)).val c) R σ| ≤
      look hab (pendantAction β p a b s h) (fun τ => (τ (.inr x)).val a) R σ := by
  have h1 := abs_level_le p x hab σ hx hβ hs hs1 hh hh1 hac (φ := fun y => y) (ψ := fun _ => 1)
    continuous_id continuous_const fun _ hy => hy
  simpa only [mul_one] using h1

/-- The Cauchy inequality with the weight `X`. -/
theorem level_mul_sq_le (hac : a ≠ c) {w : ℝ → ℝ} (hw : Continuous w) :
    look hab (pendantAction β p a b s h)
        (fun τ => (τ (.inr x)).val a * w ((τ (.inr x)).val c)) R σ ^ 2 ≤
      look hab (pendantAction β p a b s h) (fun τ => (τ (.inr x)).val a) R σ *
        look hab (pendantAction β p a b s h)
          (fun τ => (τ (.inr x)).val a * w ((τ (.inr x)).val c) ^ 2) R σ := by
  let X := gaze β p s h x hab σ R
  let P := seen β p s h x hab R σ fun t => t.val a * w (t.val c)
  let Q := seen β p s h x hab R σ fun t => t.val a * w (t.val c) ^ 2
  have ha := continuous_spin (N := N) a
  have hf : Continuous fun t : Spin N => w (t.val c) := hw.comp (continuous_spin c)
  have h1 (l : ℝ) : 0 ≤ Q - (2 * l * P - l ^ 2 * X) := by
    have h2 := (abs_nonneg _).trans (abs_level_le (β := β) (s := s) (h := h) p x hab σ hx hβ hs
      hs1 hh hh1 hac (φ := fun _ => 0) (ψ := fun y => (w y - l) ^ 2) continuous_const
      ((hw.sub continuous_const).pow 2) fun y _ => by simpa using sq_nonneg (w y - l))
    refine h2.trans_eq ?_
    have i1 : Continuous fun t : Spin N => t.val a * w (t.val c) := ha.mul hf
    have i2 : Continuous fun t : Spin N => t.val a * w (t.val c) ^ 2 := ha.mul (hf.pow 2)
    rw [show X = seen β p s h x hab R σ fun t => t.val a from rfl,
      ← seen_const_mul β p s h x hab σ hx _ i1, ← seen_const_mul β p s h x hab σ hx _ ha,
      ← seen_sub β p s h x hab σ hx (F := fun t => 2 * l * (t.val a * w (t.val c)))
        (G := fun t => l ^ 2 * t.val a) (continuous_const.mul i1) (continuous_const.mul ha),
      ← seen_sub β p s h x hab σ hx i2 (G := fun t => 2 * l * (t.val a * w (t.val c)) -
        l ^ 2 * t.val a) ((continuous_const.mul i1).sub (continuous_const.mul ha))]
    refine congrArg (fun F => look hab (pendantAction β p a b s h) F R σ) (funext fun τ => ?_)
    ring
  have hX : 0 ≤ X := gaze_nonneg p x hab σ hx hβ hs hs1 hh hh1
  change P ^ 2 ≤ X * Q
  rcases hX.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    by_contra hn
    have hP : P ≠ 0 := fun h => hn (by rw [h]; norm_num)
    have h3 := h1 ((Q + 1) / (2 * P))
    rw [← h0, mul_zero, sub_zero] at h3
    have h4 : 2 * ((Q + 1) / (2 * P)) * P = Q + 1 := by field_simp
    rw [h4] at h3
    linarith only [h3]
  · have h3 := mul_nonneg h0.le (h1 (P / X))
    have h4 : X * (Q - (2 * (P / X) * P - (P / X) ^ 2 * X)) = X * Q - P ^ 2 := by
      field_simp
      ring
    rw [h4] at h3
    linarith only [h3]

end Bound

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site
end

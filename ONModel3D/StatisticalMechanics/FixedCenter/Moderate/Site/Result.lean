module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site.Level

/-! The one-site bounds of an unread pendant, moderate.md, last paragraph of section 4. The
comparisons of the means are in Level.lean. Here is the weighted inequality for the linear
term of one reading, with an absolute constant. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site

open MeasureTheory LeeYang PhaseDiagram

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {a b c : Fin N}
  {β : ℝ} (p : Site →+ T) {s h : ℝ} (x : T) (hab : a ≠ b) {R : Finset (Vertex T)}
  (σ : Vertex T → Spin N) (hx : .inr x ∉ R) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs1 : s ≤ 1)

section Linear

variable (hh : 0 < h) (hh1 : h ≤ 1) {w w' : ℝ → ℝ} (hd : ∀ y, HasDerivAt w (w' y) y)
  (hw : Continuous w')
include hx hβ hs hs1 hh hh1

theorem level_pos :
    0 < look hab (pendantAction β p a b s h) (fun τ => (τ (.inr x)).val a) R σ :=
  (div_pos (mul_pos (Real.exp_pos _) hh) (Nat.cast_pos.mpr N.pos)).trans_le
    (level_lower p x hab σ hx hβ hs hs1 hh.le hh1)

include hd hw

/-- The weighted inequality for a function of `Y` which vanishes at zero. -/
theorem linear_sq_le (hca : c ≠ a) (hcb : c ≠ b) {r : ℝ} (hr : |r| ≤ 1) :
    look hab (pendantAction β p a b s h) (fun τ => (τ (.inr x)).val a *
        (((τ (.inr x)).val c - r) * (w ((τ (.inr x)).val c) - w 0))) R σ ^ 2 ≤
      Real.exp 64 / look hab (pendantAction β p a b s h) (fun τ => (τ (.inr x)).val a) R σ ^ 2 *
        look hab (pendantAction β p a b s h) (fun τ =>
          ((τ (.inr x)).val a ^ 2 - (τ (.inr x)).val b ^ 2) * w' ((τ (.inr x)).val c) ^ 2) R σ := by
  have hX := level_pos p x hab σ hx hβ hs hs1 hh hh1
  have hc : Continuous w := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  let f (y : ℝ) : ℝ := w y - w 0
  have hf : Continuous f := hc.sub continuous_const
  have h1 := abs_level_le (β := β) (s := s) (h := h) p x hab σ hx hβ hs hs1 hh.le hh1 hca.symm
    (φ := fun y => (y - r) * f y) (ψ := fun y => 2 * |f y|)
    ((continuous_id.sub continuous_const).mul hf) (continuous_const.mul hf.abs) fun y hy => by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have := abs_sub y r
      linarith only [this, hy, hr]
  have h2 := (level_bounds (β := β) (s := s) (h := h) p x hab σ hx hβ hs hs1 hh.le hh1 hca.symm
    (ψ := fun y => 2 * |f y|) (continuous_const.mul hf.abs) fun y => by positivity).2
  have h3 := hardy (N := N) hca.symm (f := f) (f' := w') (fun y => (hd y).sub_const _) hw
    (sub_self _)
  have h4 := split_bound (β := β) (s := s) (h := h) p x hab σ hx hβ hs hs1 hh.le hh1 hca hcb
    (ψ := fun y => w' y ^ 2) (hw.pow 2) fun y => sq_nonneg _
  let X := look hab (pendantAction β p a b s h) (fun τ => (τ (.inr x)).val a) R σ
  let S := ∫ t : Spin N, (1 - t.val c ^ 2) * |f (t.val c)| ∂sphereLaw N
  let B := ∫ t : Spin N, (1 - t.val c ^ 2) ^ 4 * w' (t.val c) ^ 2 ∂sphereLaw N
  have e : ∫ t : Spin N, (1 - t.val c ^ 2) * (2 * |f (t.val c)|) ∂sphereLaw N = 2 * S := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t => by ring)
  rw [e] at h2
  have h5 := h1.trans h2
  have h6 := pow_le_pow_left₀ (abs_nonneg _) h5 2
  rw [sq_abs] at h6
  refine h6.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hX 2)]
  change (Real.exp 8 * X * (2 * S)) ^ 2 * X ^ 2 ≤ _
  change S ^ 2 ≤ 4 * B at h3
  change Real.exp (-43) * X ^ 4 * B ≤ _ at h4
  have e1 : 16 ≤ Real.exp 5 := by
    have h7 := Real.add_one_le_exp 1
    have h8 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by linarith only [h7] :
      2 ≤ Real.exp 1) 5
    rw [← Real.exp_natCast_mul] at h8
    norm_num at h8
    linarith only [h8]
  have e2 : Real.exp 64 * Real.exp (-43) = Real.exp 5 * Real.exp 8 ^ 2 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
    norm_num
  have hB : 0 ≤ B := integral_nonneg fun t => by positivity
  have h7 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos 64).le
  refine le_trans ?_ h7
  have h8 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 * Real.exp 8 ^ 2 * X ^ 4)
  have h9 := mul_le_mul_of_nonneg_right e1 (by positivity : 0 ≤ Real.exp 8 ^ 2 * X ^ 4 * B)
  calc
    _ = 4 * Real.exp 8 ^ 2 * X ^ 4 * S ^ 2 := by ring
    _ ≤ 4 * Real.exp 8 ^ 2 * X ^ 4 * (4 * B) := h8
    _ = 16 * (Real.exp 8 ^ 2 * X ^ 4 * B) := by ring
    _ ≤ Real.exp 5 * (Real.exp 8 ^ 2 * X ^ 4 * B) := h9
    _ = (Real.exp 64 * Real.exp (-43)) * (X ^ 4 * B) := by
      rw [e2]
      ring
    _ = _ := by ring

/-- The weighted inequality at the center of the law of `Y` with the weight `X`. -/
theorem centered_sq_le (hca : c ≠ a) (hcb : c ≠ b) :
    look hab (pendantAction β p a b s h) (fun τ => (τ (.inr x)).val a *
        (((τ (.inr x)).val c -
          look hab (pendantAction β p a b s h)
              (fun τ => (τ (.inr x)).val a * (τ (.inr x)).val c) R σ /
            look hab (pendantAction β p a b s h) (fun τ => (τ (.inr x)).val a) R σ) *
          w ((τ (.inr x)).val c))) R σ ^ 2 ≤
      Real.exp 64 / look hab (pendantAction β p a b s h) (fun τ => (τ (.inr x)).val a) R σ ^ 2 *
        look hab (pendantAction β p a b s h) (fun τ =>
          ((τ (.inr x)).val a ^ 2 - (τ (.inr x)).val b ^ 2) * w' ((τ (.inr x)).val c) ^ 2) R σ := by
  have hX := level_pos p x hab σ hx hβ hs hs1 hh hh1
  let X := look hab (pendantAction β p a b s h) (fun τ => (τ (.inr x)).val a) R σ
  let d := look hab (pendantAction β p a b s h)
    (fun τ => (τ (.inr x)).val a * (τ (.inr x)).val c) R σ
  have hr : |d / X| ≤ 1 := by
    rw [abs_div, abs_of_pos hX, div_le_one hX]
    exact abs_cross_le p x hab σ hx hβ hs hs1 hh.le hh1 hca.symm
  refine le_of_eq_of_le (congrArg (· ^ 2) ?_)
    (linear_sq_le p x hab σ hx hβ hs hs1 hh hh1 hd hw hca hcb hr)
  have ha := continuous_spin (N := N) a
  have hc := continuous_spin (N := N) c
  have hv : Continuous w := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  have i1 : Continuous fun t : Spin N => t.val a * ((t.val c - d / X) * w (t.val c)) :=
    ha.mul ((hc.sub continuous_const).mul (hv.comp hc))
  have i2 : Continuous fun t : Spin N => t.val a * t.val c := ha.mul hc
  have e1 : look hab (pendantAction β p a b s h) (fun τ => (τ (.inr x)).val a *
      (((τ (.inr x)).val c - d / X) * (w ((τ (.inr x)).val c) - w 0))) R σ =
      seen β p s h x hab R σ (fun t => t.val a * ((t.val c - d / X) * w (t.val c)) -
        w 0 * (t.val a * t.val c - d / X * t.val a)) :=
    congrArg (fun F => look hab (pendantAction β p a b s h) F R σ) (funext fun τ => by ring)
  rw [e1, seen_sub β p s h x hab σ hx i1 (G := fun t =>
      w 0 * (t.val a * t.val c - d / X * t.val a))
      (continuous_const.mul (i2.sub (continuous_const.mul ha))),
    seen_const_mul β p s h x hab σ hx _ (F := fun t => t.val a * t.val c - d / X * t.val a)
      (i2.sub (continuous_const.mul ha)),
    seen_sub β p s h x hab σ hx i2 (G := fun t => d / X * t.val a) (continuous_const.mul ha),
    seen_const_mul β p s h x hab σ hx _ ha]
  have e2 : seen β p s h x hab R σ (fun t => t.val a * t.val c) -
      d / X * seen β p s h x hab R σ (fun t => t.val a) = 0 := by
    change d - d / X * X = 0
    rw [div_mul_cancel₀ _ hX.ne', sub_self]
  rw [e2, mul_zero, sub_zero]
  rfl

end Linear

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site
end

module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Site.Harmonic
import Mathlib.Tactic

/-! The single-site weighted estimate with the pre-reading second harmonic
in the denominator, as needed at each decision of the repeated scan. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site

open MeasureTheory Moderate
open Moderate.Site (seen seen_sub seen_const_mul level_pos abs_level_le level_bounds hardy
  abs_cross_le continuous_spin)
open Moderate.Sweep (first)

def constant : ℝ := Real.exp 64

theorem constant_pos : 0 < constant := Real.exp_pos _

private theorem coefficient_le : 16 * Real.exp 8 ^ 2 ≤ constant * Real.exp (-7) := by
  have h1 := Real.add_one_le_exp 1
  have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by linarith only [h1] :
    2 ≤ Real.exp 1) 5
  rw [← Real.exp_natCast_mul] at h2
  norm_num at h2
  refine le_trans (mul_le_mul_of_nonneg_right (show 16 ≤ Real.exp 5 by linarith) (sq_nonneg _)) ?_
  rw [constant, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  norm_num

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {a b c : Fin N}
  {β : ℝ} (p : Site →+ T) {s h : ℝ} (x : T) (hab : a ≠ b) {R : Finset (Vertex T)}
  (σ : Vertex T → Spin N) (hx : .inr x ∉ R) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs1 : s ≤ 1)

section Linear

variable (hh : 0 < h) (hh1 : h ≤ 1) {w w' : ℝ → ℝ} (hd : ∀ y, HasDerivAt w (w' y) y)
  (hw : Continuous w')
include hx hβ hs hs1 hh hh1

include hd hw

/-- The weighted inequality for a function of `Y` which vanishes at zero. -/
theorem linear_sq_le (hca : c ≠ a) (hcb : c ≠ b) {r : ℝ} (hr : |r| ≤ 1) :
    look hab (pendantAction β p a b s h) (fun τ => (τ (.inr x)).val a *
        (((τ (.inr x)).val c - r) * (w ((τ (.inr x)).val c) - w 0))) R σ ^ 2 ≤
      constant * (first β p s h x hab R σ ^ 2 / harmonic β p s h x hab R σ) *
        look hab (pendantAction β p a b s h) (fun τ =>
          ((τ (.inr x)).val a ^ 2 - (τ (.inr x)).val b ^ 2) * w' ((τ (.inr x)).val c) ^ 2) R σ := by
  have hA := harmonic_pos p x hab σ hx hβ hs hs1 hh hh1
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
  have h4 := harmonic_lower (β := β) (s := s) (h := h) p x hab σ hx hβ hs hs1 hh.le hh1 hca hcb
    (ψ := fun y => w' y ^ 2) (hw.pow 2) fun y => sq_nonneg _
  let X := look hab (pendantAction β p a b s h) (fun τ => (τ (.inr x)).val a) R σ
  let S := ∫ t : Spin N, (1 - t.val c ^ 2) * |f (t.val c)| ∂sphereLaw N
  let B := ∫ t : Spin N, (1 - t.val c ^ 2) ^ 4 * w' (t.val c) ^ 2 ∂sphereLaw N
  have e : ∫ t : Spin N, (1 - t.val c ^ 2) * (2 * |f (t.val c)|) ∂sphereLaw N = 2 * S := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t => by ring)
  rw [e] at h2
  have h6 := pow_le_pow_left₀ (abs_nonneg _) (h1.trans h2) 2
  rw [sq_abs] at h6
  let A := harmonic β p s h x hab R σ
  have hB : 0 ≤ B := integral_nonneg fun _ => by positivity
  have hc0 := constant_pos
  refine h6.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h4
    (show 0 ≤ constant * (X ^ 2 / A) from mul_nonneg hc0.le (div_nonneg (sq_nonneg _) hA.le))))
  change S ^ 2 ≤ 4 * B at h3
  change (Real.exp 8 * X * (2 * S)) ^ 2 ≤ constant * (X ^ 2 / A) * (Real.exp (-7) * A * B)
  calc
    _ = 4 * Real.exp 8 ^ 2 * X ^ 2 * S ^ 2 := by ring
    _ ≤ 4 * Real.exp 8 ^ 2 * X ^ 2 * (4 * B) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (16 * Real.exp 8 ^ 2) * (X ^ 2 * B) := by ring
    _ ≤ constant * Real.exp (-7) * (X ^ 2 * B) :=
      mul_le_mul_of_nonneg_right coefficient_le (by positivity)
    _ = _ := by
      have ha : 0 < A := hA
      field_simp

/-- The weighted inequality at the center of the law of `Y` with the weight `X`. -/
theorem centered_sq_le (hca : c ≠ a) (hcb : c ≠ b) :
    look hab (pendantAction β p a b s h) (fun τ => (τ (.inr x)).val a *
        (((τ (.inr x)).val c -
          look hab (pendantAction β p a b s h)
              (fun τ => (τ (.inr x)).val a * (τ (.inr x)).val c) R σ /
            look hab (pendantAction β p a b s h) (fun τ => (τ (.inr x)).val a) R σ) *
          w ((τ (.inr x)).val c))) R σ ^ 2 ≤
      constant * (first β p s h x hab R σ ^ 2 / harmonic β p s h x hab R σ) *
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

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site

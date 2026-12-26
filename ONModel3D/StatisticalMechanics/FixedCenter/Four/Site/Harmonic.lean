module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Site.Comparison
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Pendant
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Result
import Mathlib.Tactic

/-! A weighted lower bound for the second harmonic of an unread pendant
in terms of its value before the reading. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site

open MeasureTheory Moderate
open Moderate.Site (seen seen_eq heap continuous_spin total_pos sphere_integrable sliceLaw)
open Moderate.Sweep (first)

variable {N : ℕ+} {a b c : Fin N} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {β : ℝ} (p : Site →+ T) {s h : ℝ} (x : T) (hab : a ≠ b) {R : Finset (Vertex T)}
  (σ : Vertex T → Spin N) (hx : .inr x ∉ R) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs1 : s ≤ 1)

variable (β s h R) in
def harmonic : ℝ := look hab (pendantAction β p a b s h)
  (fun τ => (τ (.inr x)).val a ^ 2 - (τ (.inr x)).val b ^ 2) R σ

include hβ hs in
theorem first_pow_four (hh : 0 ≤ h) :
    first β p s h x hab R σ ^ 4 ≤ harmonic β p s h x hab R σ := by
  rw [first, harmonic, Compare.pendantAction_eq]
  exact Compare.look_pow_four_le (Compare.easy_pendant hab hβ hs hh) _ _ R σ _

include hx hβ hs hs1 in
theorem harmonic_pos (hh : 0 < h) (hh1 : h ≤ 1) : 0 < harmonic β p s h x hab R σ :=
  (pow_pos (Moderate.Site.level_pos p x hab σ hx hβ hs hs1 hh hh1) 4).trans_le
    (first_pow_four p x hab σ hβ hs hh.le)

include hβ hs hs1 in
private theorem sym_weight (hh : 0 ≤ h) (hh1 : h ≤ 1) (hca : c ≠ a) (hcb : c ≠ b)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (h0 : ∀ y, 0 ≤ ψ y) :
    let F := sym a (sym b (probe β p s h x hab R σ))
    Real.exp (-7) * (∫ t, F t ∂sphereLaw N) *
      (∫ t, (1 - t.val c ^ 2) ^ 4 * ψ (t.val c) ∂sphereLaw N) ≤
      ∫ t, F t * ψ (t.val c) ∂sphereLaw N := by
  let F := sym a (sym b (probe β p s h x hab R σ))
  let P := ∫ τ, prefactor β p s h x a b τ ∂sliceLaw hab R σ
  have hF : Continuous F := continuous_sym _ (continuous_sym _ (continuous_probe _ _ _ _ _ _ _ _))
  have he := sym_bounds p x hab hβ hs hs1 hh hh1 R σ
  have hP : 0 ≤ P := integral_nonneg fun τ =>
    (kernel_bounds p x hab hβ hs hs1 hh hh1 (σ (.inr x)) τ).1
  have hi := sphere_integrable (continuous_pair a b)
  have hu : ∫ t, F t ∂sphereLaw N ≤ Real.exp 6 * P * ∫ t, pair a b t ∂sphereLaw N := by
    rw [← integral_const_mul]
    exact integral_mono (sphere_integrable hF) (hi.const_mul _) (fun t => (he t).2.2)
  have hm := hψ.comp (continuous_spin c)
  have hl : Real.exp (-1) * P * (∫ t, pair a b t * ψ (t.val c) ∂sphereLaw N) ≤
      ∫ t, F t * ψ (t.val c) ∂sphereLaw N := by
    rw [← integral_const_mul]
    refine integral_mono ((sphere_integrable ((continuous_pair a b).mul hm)).const_mul _)
      (sphere_integrable (hF.mul hm)) (fun t => ?_)
    exact (mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (he t).2.1 (h0 _))
  let M := ∫ t, (1 - t.val c ^ 2) ^ 4 * ψ (t.val c) ∂sphereLaw N
  have hM : 0 ≤ M := integral_nonneg fun t => mul_nonneg (by positivity) (h0 _)
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (Real.exp_pos (-7)).le) hM) ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (pair_lower hab hca hcb hψ h0)
    (mul_nonneg (Real.exp_pos _).le hP)).trans hl)
  rw [show Real.exp (-1) = Real.exp (-7) * Real.exp 6 by rw [← Real.exp_add]; norm_num]
  ring

include hx hβ hs hs1 in
theorem harmonic_lower (hh : 0 ≤ h) (hh1 : h ≤ 1) (hca : c ≠ a) (hcb : c ≠ b)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (h0 : ∀ y, 0 ≤ ψ y) :
    Real.exp (-7) * harmonic β p s h x hab R σ *
      (∫ t, (1 - t.val c ^ 2) ^ 4 * ψ (t.val c) ∂sphereLaw N) ≤
      look hab (pendantAction β p a b s h)
        (fun τ => ((τ (.inr x)).val a ^ 2 - (τ (.inr x)).val b ^ 2) * ψ ((τ (.inr x)).val c)) R σ := by
  let f (t : Spin N) := t.val a ^ 2 - t.val b ^ 2
  have hf : Continuous f := ((continuous_spin a).pow 2).sub ((continuous_spin b).pow 2)
  have hg : Continuous fun t : Spin N => f t * ψ (t.val c) := hf.mul (hψ.comp (continuous_spin c))
  change Real.exp (-7) * seen β p s h x hab R σ f * _ ≤
    seen β p s h x hab R σ (fun t => f t * ψ (t.val c))
  rw [seen_eq β p s h x hab σ hx hf, seen_eq β p s h x hab σ hx hg,
    ← mul_div_assoc, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (total_pos p x hab σ hs hs1 hh hh1).le
  have he := integral_probe β p s h x hab R σ hca hcb (ψ := fun _ => 1) continuous_const
  simp only [mul_one] at he
  unfold f
  rw [he, integral_probe β p s h x hab R σ hca hcb hψ]
  exact sym_weight p x hab σ hβ hs hs1 hh hh1 hca hcb hψ h0

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site

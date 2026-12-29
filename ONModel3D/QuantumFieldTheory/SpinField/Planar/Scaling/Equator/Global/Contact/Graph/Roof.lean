module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Graph.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The cap of a finite extension uses the positive part of the
horizontal coordinate measured from the end of the extension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Graph

open Set

variable {R x L a v : ℝ}

private theorem clipped (hR : 0 < R) (hv : 0 ≤ v) (hx : x ∈ Icc 0 (99*R/100)) :
    |max 0 (x-v*R)| ≤ 99*R/100 := by
  rw [abs_of_nonneg (le_max_left ..)]
  exact (max_le hx.1 (sub_le_self _ (mul_nonneg hv hR.le))).trans hx.2

theorem roof_gap (hR : 0 < R) (hv : 0 ≤ v) (hx : x ∈ Icc 0 (99*R/100)) :
    0 ≤ roof R v x - arc R x ∧ roof R v x - arc R x ≤ 20*min (x^2/R) (x*v) := by
  let s := max 0 (x-v*R)
  have hs : 0 ≤ s := le_max_left ..
  have hu : s ≤ x := max_le hx.1 (sub_le_self _ (mul_nonneg hv hR.le))
  have hp : x-s ≤ v*R := by
    linarith only [show x-v*R ≤ s from le_max_right ..]
  have hc := clipped hR hv hx
  have ht : |x| ≤ 99*R/100 := by rw [abs_of_nonneg hx.1]; exact hx.2
  have h₀ : 0 ≤ arc R s - arc R x := sub_nonneg.mpr
    (Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ hs hu 2) _))
  have he : (arc R s - arc R x)*(arc R s + arc R x) = x^2-s^2 := by
    linarith only [arc_sq hR hc,arc_sq hR ht]
  have hm : (arc R s - arc R x)*(R/5) ≤ x^2-s^2 :=
    (mul_le_mul_of_nonneg_left
      (by linarith only [arc_lower hR hc,arc_lower hR ht] : R/5 ≤ arc R s + arc R x) h₀).trans_eq he
  refine ⟨h₀,?_⟩
  change arc R s - arc R x ≤ _
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 20)]
  refine le_min ?_ ?_
  · rw [← mul_div_assoc,le_div_iff₀ hR]
    linarith only [hm,sq_nonneg x,sq_nonneg s]
  apply le_of_mul_le_mul_right _ hR
  have hb := mul_le_mul hp (show x+s ≤ 2*x by linarith only [hu])
    (add_nonneg hx.1 hs) (mul_nonneg hv hR.le)
  linarith only [hb,hm,mul_nonneg (mul_nonneg hx.1 hv) hR.le]

private theorem clipped_square (c x y : ℝ) :
    let s := max 0 (x-c)
    let t := max 0 (y-c)
    t^2-s^2-2*s*(y-x) ∈ Icc 0 ((y-x)^2) := by
  dsimp only
  rcases le_total x c with hx|hx <;> rcases le_total y c with hy|hy
  · rw [max_eq_left (sub_nonpos.mpr hx),max_eq_left (sub_nonpos.mpr hy)]
    simpa using sq_nonneg (y-x)
  · rw [max_eq_left (sub_nonpos.mpr hx),max_eq_right (sub_nonneg.mpr hy)]
    constructor
    · simpa using sq_nonneg (y-c)
    simpa using pow_le_pow_left₀ (sub_nonneg.mpr hy) (sub_le_sub_left hx y) 2
  · rw [max_eq_right (sub_nonneg.mpr hx),max_eq_left (sub_nonpos.mpr hy)]
    constructor
    · linarith only [sq_nonneg (x-c),mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
    linarith only [sq_nonneg (y-c)]
  rw [max_eq_right (sub_nonneg.mpr hx),max_eq_right (sub_nonneg.mpr hy)]
  rw [show (y-c)^2-(x-c)^2-2*(x-c)*(y-x) = (y-x)^2 by ring]
  exact ⟨sq_nonneg _,le_rfl⟩

theorem roof_regular (hR : 0 < R) (hv : 0 ≤ v) (hL : 0 < L) (hLR : L ≤ R)
    (hx : ∀ u ∈ Icc (x-a) (x+a), u ∈ Icc 0 (99*R/100)) :
    Shoulder.Regular .curved 10000 L a (roof R v) x := by
  let f := fun t => max 0 (x+t-v*R)
  have hu (t : ℝ) (ht : t ∈ Icc (-a) a) : |f t| ≤ 99*R/100 :=
    clipped hR hv (hx _ ⟨by linarith only [ht.1],by linarith only [ht.2]⟩)
  refine ⟨fun t => -(f t)/arc R (f t),⟨fun t ht => arc_slope hR (hu t ht),?_⟩⟩
  intro s hs t ht
  refine arc_error (x := s) (y := t) hR hL hLR (hu s hs) (hu t ht) ?_ ?_
  · rw [max_comm (0:ℝ),max_comm (0:ℝ)]
    simpa only [sub_sub_sub_cancel_right,add_sub_add_left_eq_sub] using
      abs_max_sub_max_le_abs (x+t-v*R) (x+s-v*R) 0
  simpa only [add_sub_add_left_eq_sub] using clipped_square (v*R) (x+s) (x+t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Graph
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Graph.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! On the closed central part of a circle, two difference of squares
identities control the height and the tangent error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Graph

open Set

variable {R x y L a : ℝ}


theorem arc_lower (hR : 0 < R) (hx : |x| ≤ 99*R/100) :
    R/10 ≤ arc R x := by
  apply Real.le_sqrt_of_sq_le
  nlinarith only [sq_pos_of_pos hR,sq_abs x,pow_le_pow_left₀ (abs_nonneg x) hx 2]

theorem arc_sq (hR : 0 < R) (hx : |x| ≤ 99*R/100) :
    arc R x ^ 2 = R^2 - x^2 := by
  exact Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq.mpr
    ((hx.trans (by linarith only [hR] : 99*R/100 ≤ R)).trans (le_abs_self _))))

theorem arc_lip (hR : 0 < R) (hx : |x| ≤ 99*R/100) (hy : |y| ≤ 99*R/100) :
    |arc R x - arc R y| ≤ 10*|x-y| := by
  have hc : R/5 ≤ arc R x + arc R y := by
    linarith only [arc_lower hR hx,arc_lower hR hy]
  have hp := (by positivity : 0 < R/5).trans_le hc
  have he : (arc R x - arc R y) * (arc R x + arc R y) = -(x-y)*(x+y) := by
    linarith only [arc_sq hR hx,arc_sq hR hy]
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp,← abs_mul,he,abs_mul,abs_neg,abs_of_pos hp,mul_comm 10,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact (abs_add_le _ _).trans (by linarith only [hx,hy,hc,hR])

theorem arc_slope (hR : 0 < R) (hx : |x| ≤ 99*R/100) : |-x / arc R x| ≤ 10000 := by
  have ha : 0 < arc R x := (by positivity : 0 < R/10).trans_le (arc_lower hR hx)
  rw [abs_div,abs_neg,abs_of_pos ha,div_le_iff₀ ha]
  linarith only [hx,arc_lower hR hx,hR]

/-- At the end of a straight tube it suffices to control the square of
the truncated abscissa. The abscissa itself has a corner at the join. -/
theorem arc_error {s t : ℝ} (hR : 0 < R) (hL : 0 < L) (hLR : L ≤ R)
    (hs : |s| ≤ 99*R/100) (ht : |t| ≤ 99*R/100)
    (hd : |t-s| ≤ |y-x|) (hq : t^2 - s^2 - 2*s*(y-x) ∈ Icc 0 ((y-x)^2)) :
    |arc R t - arc R s - (-s / arc R s)*(y-x)| ≤ 10000/L*(y-x)^2 := by
  have ha : 0 < arc R s := (by positivity : 0 < R/10).trans_le (arc_lower hR hs)
  have hm := (arc_lip hR ht hs).trans (mul_le_mul_of_nonneg_left hd (by norm_num))
  have he : (arc R t - arc R s - (-s / arc R s)*(y-x)) * (2*arc R s) =
      -((arc R t - arc R s)^2 + (t^2 - s^2 - 2*s*(y-x))) := by
    rw [sub_mul,mul_right_comm (-s / arc R s),mul_comm 2 (arc R s),← mul_assoc (-s / arc R s),
      div_mul_cancel₀ _ ha.ne']
    linarith only [arc_sq hR hs,arc_sq hR ht]
  have hlo : 0 < L/5 := by positivity
  have hhi : L/5 ≤ 2*arc R s := by linarith only [arc_lower hR hs,hLR]
  apply le_of_mul_le_mul_right _ (hlo.trans_le hhi)
  rw [← abs_of_pos (hlo.trans_le hhi),← abs_mul,he,abs_neg,abs_of_nonneg
    (add_nonneg (sq_nonneg _) hq.1),abs_of_pos (hlo.trans_le hhi)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hhi (by positivity))
  rw [show 10000/L*(y-x)^2*(L/5) = 2000*(y-x)^2 by
    calc
      _ = (10000/L*L) * ((y-x)^2/5) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hL.ne']; ring]
  nlinarith only [hq.2,sq_nonneg (y-x),sq_abs (y-x),sq_abs (arc R t - arc R s),
    pow_le_pow_left₀ (abs_nonneg _) hm 2]

theorem arc_regular (hR : 0 < R) (hL : 0 < L) (hLR : L ≤ R)
    (hx : ∀ u ∈ Icc (x-a) (x+a), |u| ≤ 99*R/100) :
    Shoulder.Regular .curved 10000 L a (arc R) x := by
  have hu (t : ℝ) (ht : t ∈ Icc (-a) a) : |x+t| ≤ 99*R/100 :=
    hx _ ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  refine ⟨fun t => -(x+t)/arc R (x+t),⟨fun t ht => arc_slope hR (hu t ht),?_⟩⟩
  intro s hs t ht
  refine arc_error (x := s) (y := t) hR hL hLR (hu s hs) (hu t ht) (by rw [add_sub_add_left_eq_sub]) ?_
  rw [show (x+t)^2 - (x+s)^2 - 2*(x+s)*(t-s) = (t-s)^2 by ring]
  exact ⟨sq_nonneg _,le_rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Graph
end

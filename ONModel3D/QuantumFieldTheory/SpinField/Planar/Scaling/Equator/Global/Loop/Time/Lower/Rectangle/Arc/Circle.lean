module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Slit.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Graph.Circle
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.InnerMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The visible arc of a circle is the graph of an admissible slit.
Shrinking its disk moves the center by at most a fixed fraction of
the decrease in radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit

open Set Metric Real
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Graph (arc_sq)

private def clip (y : ℝ) := min (max y (-1)) 1

private theorem clip_eq {y : ℝ} (hy : |y| ≤ 1) : clip y = y := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hy
  rw [clip,max_eq_left h₁,min_eq_left h₂]

private theorem abs_clip_le (y : ℝ) : |clip y| ≤ 1 :=
  abs_le.mpr ⟨le_min (le_max_right ..) (by norm_num),min_le_right ..⟩

private theorem clip_lip (x y : ℝ) : |clip x-clip y| ≤ |x-y| := by
  have h : LipschitzWith 1 clip := (LipschitzWith.id.max_const (-1)).min_const 1
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using h.dist_le_mul x y

private theorem small_arc_sq {L r x : ℝ} (hL : 0 < L) (hsmall : r < L/8) (hx : |x| ≤ r) :
    (Graph.arc L x)^2 = L^2-x^2 :=
  arc_sq hL (hx.trans (by linarith only [hL,hsmall]))

private theorem small_arc_lower {L r x : ℝ} (hsmall : r < L/8) (hx : |x| ≤ r) :
    L/2 ≤ Graph.arc L x := by
  apply Real.le_sqrt_of_sq_le
  have h := pow_le_pow_left₀ (abs_nonneg x) (hx.trans hsmall.le) 2
  rw [sq_abs] at h
  nlinarith only [h,sq_nonneg L]

private theorem small_arc_lip {L r x y : ℝ} (hL : 0 < L) (hsmall : r < L/8)
    (hx : |x| ≤ r) (hy : |y| ≤ r) : |Graph.arc L x-Graph.arc L y| ≤ |x-y| /4 := by
  let A := Graph.arc L x
  let B := Graph.arc L y
  have hAB : L ≤ A+B := by linarith only [small_arc_lower hsmall hx,small_arc_lower hsmall hy]
  have hp : 0 < A+B := hL.trans_le hAB
  have he : (A-B)*(A+B) = -(x-y)*(x+y) := by
    have hx' : A^2 = L^2-x^2 := small_arc_sq hL hsmall hx
    have hy' : B^2 = L^2-y^2 := small_arc_sq hL hsmall hy
    linarith only [hx',hy']
  apply le_of_mul_le_mul_right _ hp
  rw [show Graph.arc L x = A from rfl,show Graph.arc L y = B from rfl,
    ← abs_of_pos hp,← abs_mul,he,abs_mul,abs_neg,abs_of_pos hp]
  rw [show |x-y| /4*(A+B) = |x-y| *((A+B)/4) by ring]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (abs_add_le _ _).trans (by linarith only [hx,hy,hsmall,hAB])

private def arcCurve {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (hsmall : r < L/8) : Curve where
  offset y := (Graph.arc L r - Graph.arc L (r*clip y))/r
  top := by simp [clip]
  bottom := by simp [clip,Graph.arc]
  bound y := by
    let x := r*clip y
    have hx : |x| ≤ r := by
      change |r*clip y| ≤ r
      rw [abs_mul,abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le (abs_clip_le y)
    have h : |Graph.arc L r - Graph.arc L (|x|)| ≤ |r - (|x|)| /4 :=
      small_arc_lip hL hsmall (by rw [abs_of_pos hr]) (by rw [abs_abs]; exact hx)
    rw [show Graph.arc L |x| = Graph.arc L x by simp only [Graph.arc,sq_abs],
      abs_of_nonneg (sub_nonneg.mpr hx)] at h
    change |(Graph.arc L r-Graph.arc L x)/r| ≤ 1/4
    rw [abs_div,abs_of_pos hr,div_le_iff₀ hr]
    linarith only [h,abs_nonneg x]
  lip x y := by
    have hlim (u : ℝ) : |r*clip u| ≤ r := by
      rw [abs_mul,abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le (abs_clip_le u)
    have h := small_arc_lip hL hsmall (hlim y) (hlim x)
    have hp : |r*clip y-r*clip x| ≤ r*|x-y| := by
      rw [← mul_sub,abs_mul,abs_of_pos hr,abs_sub_comm x y]
      exact mul_le_mul_of_nonneg_left (clip_lip y x) hr.le
    change |(Graph.arc L r-Graph.arc L (r*clip x))/r-(Graph.arc L r-Graph.arc L (r*clip y))/r| ≤ |x-y| /4
    rw [← sub_div, sub_sub_sub_cancel_left, abs_div,abs_of_pos hr,div_le_iff₀ hr]
    linarith only [h,hp]

theorem circle_graph {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (hsmall : r < L/8) :
    ∃ f : Curve, ∀ z ∈ closedBall (0 : ℂ) r,
      z ∈ sphere (↑(√(L^2-r^2)) : ℂ) L ↔ z.re = f.line r z.im := by
  let f := arcCurve hL hr hsmall
  let a := Graph.arc L r
  refine ⟨f,fun z hz => ?_⟩
  have hnorm : ‖z‖ ≤ r := by simpa only [mem_closedBall,dist_zero_right] using hz
  have hIm := (Complex.abs_im_le_norm z).trans hnorm
  have hRe := (le_abs_self z.re).trans ((Complex.abs_re_le_norm z).trans hnorm)
  have ha : r < a := by
    have h := small_arc_lower hsmall (show |r| ≤ r by rw [abs_of_pos hr])
    change L/2 ≤ a at h
    linarith only [h,hsmall,hL]
  have hpos : 0 ≤ a-z.re := sub_nonneg.mpr (hRe.trans ha.le)
  have hline : f.line r z.im = a-Graph.arc L z.im := by
    have hclip : clip (z.im/r) = z.im/r := by
      apply clip_eq
      rw [abs_div,abs_of_pos hr,div_le_one hr]
      exact hIm
    change r*((a-Graph.arc L (r*clip (z.im/r)))/r) = a-Graph.arc L z.im
    rw [hclip,show r*(z.im/r) = z.im by field_simp, mul_comm r,div_mul_cancel₀ _ hr.ne']
  have hSq : ‖z-(a:ℂ)‖^2 = (a-z.re)^2 + z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero]
    ring
  have hArc : (Graph.arc L z.im)^2 = L^2-z.im^2 := small_arc_sq hL hsmall hIm
  change z ∈ sphere (a:ℂ) L ↔ _
  rw [hline,mem_sphere,dist_eq_norm]
  constructor
  · intro hs
    rw [hs] at hSq
    have hEq : (a-z.re)^2 = (Graph.arc L z.im)^2 := by linarith only [hSq,hArc]
    have he := (sq_eq_sq₀ hpos (Real.sqrt_nonneg _)).mp hEq
    change a-z.re = Graph.arc L z.im at he
    linarith only [he]
  · intro he
    have hEq : ‖z-(a:ℂ)‖^2 = L^2 := by
      rw [hSq,he,sub_sub_cancel,hArc]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) hL.le).mp hEq

theorem circle_center_shift {L r d : ℝ} (hL : 0 < L) (hd : 0 < d) (hdr : d < r)
    (hsmall : r < L/8) :
    ‖(↑(√(L^2-r^2)) : ℂ) - ↑(√(L^2-d^2))‖ ≤ (r-d)/4 := by
  have hr : 0 < r := hd.trans hdr
  have h := small_arc_lip hL hsmall (show |r| ≤ r by rw [abs_of_pos hr])
    (show |d| ≤ r by rw [abs_of_pos hd]; exact hdr.le)
  rw [abs_of_pos (sub_pos.mpr hdr)] at h
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact h

theorem circle_inner_disk {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (hsmall : r < L/8)
    {B : Set ℂ} (hB : closure B ⊆ ball 0 r) :
    ∃ d ∈ Ioo 0 r,
      B ⊆ ball ((↑(√(L^2-r^2)) : ℂ) - ↑(√(L^2-d^2))) d := by
  have hB' : closure B ⊆ ball 0 (exp (log r)) := by rwa [exp_log hr]
  obtain ⟨s,hs,hBs⟩ := Contact.disk_compact_radius hB'
  rw [exp_log hr] at hs
  obtain ⟨d,hds,hdr⟩ := exists_between
    (max_lt (half_lt_self hr) (show (4*s+r)/5 < r by linarith only [hs]))
  have hd : 0 < d := (half_pos hr).trans_le ((le_max_left _ _).trans hds.le)
  have hds' : (4*s+r)/5 < d := (le_max_right _ _).trans_lt hds
  let c : ℂ := (↑(√(L^2-r^2)) : ℂ) - ↑(√(L^2-d^2))
  have hc : ‖c‖ ≤ (r-d)/4 := circle_center_shift hL hd hdr hsmall
  refine ⟨d,⟨hd,hdr⟩,fun z hz => ?_⟩
  have hz₀ := mem_ball.mp (hBs (subset_closure hz))
  rw [dist_zero_right] at hz₀
  have ht := dist_triangle z 0 c
  rw [dist_zero_right,dist_zero_left] at ht
  exact mem_ball.mpr (by linarith only [ht,hc,hds',hz₀])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit
end

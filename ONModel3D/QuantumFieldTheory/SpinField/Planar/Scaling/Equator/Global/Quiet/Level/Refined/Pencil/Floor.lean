module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Location
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The buffer rim projects to a third disk whose center stays far from the two physical centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil

open Real Set Metric Biarc Filter
open Latitude (widths belt)
open scoped Pointwise RealInnerProductSpace Topology

variable {a r u θ s b v d : ℝ} {w z : ℂ} {x : Space}

def floorPole (a r : ℝ) := pole (sin r) (-cos r) (-(a^11))
def floorSize (a r : ℝ) := 2*√(1-(a^11)^2)/(sin r+ -(a^11))

theorem floor_disk (ha : Small a) (hr : r ∈ widths) :
    rim a r = ball (floorPole a r) (floorSize a r) ∧
    ‖floorPole a r‖ ∈ Icc 3 5 ∧ floorSize a r ∈ Icc 3 5 := by
  have hp := ha.1
  have hu : a^11 ≤ 1/10000 := by
    have hi := pow_le_pow_of_le_one hp.le
      (ha.2.trans (by norm_num : (1:ℝ)/10000 ≤ 1)) (by decide : 1 ≤ 11)
    exact (by simpa using hi : a^11 ≤ a).trans ha.2
  have hq := pow_le_pow_left₀ (by positivity) hu 2
  have hv := Real.sq_sqrt (show 0 ≤ 1-(a^11)^2 by linarith only [hq])
  have hs : √(1-(a^11)^2) ∈ Icc (9/10) 1 := by
    have hz := sqrt_nonneg (1-(a^11)^2)
    constructor <;> nlinarith only [hv,hq,hz,sq_nonneg (a^11)]
  have hd : sin r+ -(a^11) ∈ Icc (44/100) (53/100) := by
    constructor <;> linarith only [hu,(band hr).sin_range.1,(band hr).sin_range.2,
      show 0 ≤ a^11 by positivity]
  have hh : 0 < sin r+ -(a^11) := lt_of_lt_of_le (by norm_num) hd.1
  have h₁ := (band hr).cos_range
  have h₂ : 0 < cos r := lt_of_lt_of_le (by norm_num) h₁.1
  refine ⟨?_,?_,?_⟩

  · ext z
    rw [rim,mem_ofPred_eq,inward,sub_eq_add_neg,← neg_mul]
    exact projected hh (show 0 < √(1-(a^11)^2) by linarith only [hs.1])
      (by linarith only [sin_sq_add_cos_sq r,hv])
  · have he : ‖floorPole a r‖ = 2*cos r/(sin r+ -(a^11)) := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity),Complex.sq_norm,Complex.normSq_apply]
      simp [floorPole,pole,sq,neg_div]
    rw [he,mem_Icc,le_div_iff₀ hh,div_le_iff₀ hh]
    constructor <;> linarith only [h₁.1,h₁.2,hd.1,hd.2]
  rw [floorSize,mem_Icc,le_div_iff₀ hh,div_le_iff₀ hh]
  constructor <;> linarith only [hs.1,hs.2,hd.1,hd.2]

theorem centers_apart (ha : Small a) (hr : r ∈ widths) :
    1/100 ≤ dist (center a r (r-delta)) (center a r (r+delta)) := by
  have hb := lowerPlane ha hr
  have hc := upperPlane ha hr
  have h : 7/1000 ≤ sin delta := by
    have h₁ := sin_ge_sub_cube (by norm_num [delta] : 0 ≤ delta)
    unfold delta at *
    linarith only [h₁]
  have hm (d : ℝ) (hd : Band d) : |loss a d*cos r| ≤ 1/100000 := by
    rw [abs_mul,abs_of_nonneg (ha.loss_bounds hd).1]
    linarith only [mul_le_of_le_one_right (ha.loss_bounds hd).1 (abs_cos_le_one r),
      ha.squared,(ha.loss_bounds hd).2]
  have h₁ : 6/1000 ≤ (center a r (r-delta)).im := by
    simp only [center,pole]
    rw [le_div_iff₀ hb.den_pos]
    have hu := tilt_eq a r (r-delta)
    rw [sub_right_comm,sub_self,zero_sub,sin_neg] at hu
    linarith only [hb.denom.2,hu,(abs_le.mp (hm _ hb.angle)).1,h]
  have h₂ : (center a r (r+delta)).im ≤ -(6/1000) := by
    simp only [center,pole]
    rw [div_le_iff₀ hc.den_pos]
    have hu := tilt_eq a r (r+delta)
    rw [add_sub_cancel_left] at hu
    linarith only [hc.denom.2,hu,(abs_le.mp (hm _ hc.angle)).2,h]
  rw [dist_eq_norm]
  refine le_trans ?_ (Complex.im_le_norm _)
  rw [Complex.sub_im]
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil
end

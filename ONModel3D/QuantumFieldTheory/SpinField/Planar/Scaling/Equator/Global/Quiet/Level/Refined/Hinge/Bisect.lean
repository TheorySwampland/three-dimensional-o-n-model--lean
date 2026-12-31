module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Hinge.Tip
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The pair of cap circles meets within linear distance of each vertical contact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Hinge

open Set Metric Real Filter
open Bow (Readout)
open Bow.Fan
open Latitude (belt widths)
open Congruence (Aim)
open scoped Topology

variable {θ d r s C : ℝ}

open Biarc
open Tip (altitude east)
open scoped RealInnerProductSpace Pointwise

variable {a b m t w l e : ℝ} {x y : Space}

structure Contact (r a b e w : ℝ) (x : Space) : Prop where
  unit : ‖x‖ = 1
  lhs : altitude a 0 x = cos r
  rhs : altitude b 0 x = cos r
  close : ‖x-tip r e‖ ≤ 10*w
  visible : -(2/3:ℝ) ≤ x 0

theorem cosine (ha : |a| ≤ w) : 1-w^2/2 ≤ cos a := by
  have he := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at he
  linarith only [he,one_sub_sq_div_two_le_cos (x := a)]

theorem meeting (hr : r ∈ widths) (he : e^2 = 1)
    (hw : w ∈ Ioc (0:ℝ) (1/1000)) (ha : |a| ≤ w) (hb : |b| ≤ w) :
    ∃ x, Contact r a b e w x := by
  let m := (a+b)/2
  let t := (a-b)/2
  have hm : |m| ≤ w := by
    unfold m
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp ha,abs_le.mp hb]
  have ht : |t| ≤ w := by
    unfold t
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp ha,abs_le.mp hb]
  have hv := pow_le_pow_left₀ hw.1.le hw.2 2
  have hc : 99/100 ≤ cos t := by linarith only [cosine ht,hv]
  have hc' : 0 < cos t := by linarith only [hc]
  have hs : 1/4 ≤ sin r := by
    linarith only [sin_ge_sub_cube (Latitude.widths_pos hr).le,
      pow_le_pow_left₀ (Latitude.widths_pos hr).le hr.2.le 3,hr.1]
  have hk : cos r ≤ 98/100 := by
    by_contra! h
    linarith only [sin_sq_add_cos_sq r,pow_le_pow_left₀ (by norm_num) hs 2,
      pow_le_pow_left₀ (by norm_num) h.le 2]

  let c := cos r / cos t
  have hc₀ : 0 < c := div_pos (by linarith only [Aim.cos_width hr]) hc'
  have hc₁ : c ≤ 1 := (div_le_one hc').mpr (hk.trans (by linarith only [hc]))
  have heq : c*cos t = cos r := div_mul_cancel₀ _ hc'.ne'
  have hl : cos r ≤ c := by linarith only [heq,mul_le_of_le_one_right hc₀.le (cos_le_one t)]
  have hn : c-cos r ≤ w^2 := by
    linarith only [heq,mul_le_mul_of_nonneg_left (cosine ht) hc₀.le,
      mul_le_of_le_one_left (sq_nonneg w) hc₁,sq_nonneg w]
  let x := triple (c*cos m) (c*sin m) (e*√(1-c^2))
  have h₁ : x 0^2+x 1^2 = c^2 := by
    change (c*cos m)^2+(c*sin m)^2 = _
    linear_combination c^2*sin_sq_add_cos_sq m
  have h₂ : ‖x‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,unit_components,h₁]
    change c^2 + (e*√(1-c^2))^2 = _
    rw [mul_pow,he,one_mul,Real.sq_sqrt (by linarith only [pow_le_pow_left₀ hc₀.le hc₁ 2])]
    ring
  have h₃ : cos r-2*w^2 ≤ x 0 := by
    change _ ≤ c*cos m
    linarith only [hl,mul_le_mul_of_nonneg_left (cosine hm) hc₀.le,
      mul_le_of_le_one_left (sq_nonneg w) hc₁,sq_nonneg w]
  have h₄ (d : ℝ) : altitude d 0 x = c*cos (d-m) := by
    simp only [altitude,east,x,triple_zero,triple_one,cos_zero,sin_zero,cos_sub]
    ring

  refine ⟨x,h₂,?_,?_,near_tip hr he h₂ hw.1 h₃ ?_ ?_,?_⟩
  · rwa [h₄,show a-m = t by unfold m t; ring]
  · rwa [h₄,show b-m = -t by unfold m t; ring,cos_neg]
  · change 0 ≤ e*(e*√(1-c^2))
    rw [← mul_assoc,← sq,he,one_mul]
    positivity
  · have hs' : 0 ≤ c+cos r := by linarith only [hc₀,Aim.cos_width hr]
    linarith only [h₁,mul_le_mul hn
      (show c+cos r ≤ 2 by linarith only [hc₁,hk]) hs' (sq_nonneg w),sq_nonneg w]
  linarith only [h₃,Aim.cos_width hr,hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Hinge
end

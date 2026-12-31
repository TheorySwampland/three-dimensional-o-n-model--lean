module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Hinge.Face
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Near either vertical contact the four regions share a quadratic barrier. Away from it, only the two outer caps contribute. -/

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

def gain : ℝ := 1000000000000

structure Regime (d w l : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ w
  scale : 100*gain*w ≤ l
  stop : l ≤ 1/10000000000

theorem Regime.width (h : Regime d w l) : 0 < w := h.pos.trans_le h.small

theorem Regime.control (h : Regime d w l) : w ≤ 1/1000000000000 := by
  have he := h.scale
  unfold gain at he
  linarith only [he,h.stop]

theorem Regime.step (h : Regime d w l) : d ∈ Ioc (0:ℝ) (1/1000) :=
  ⟨h.pos,h.small.trans (h.control.trans (by norm_num))⟩

private theorem norm_triangle (x y z : Space) :
    ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

variable {Z : ℝ → Set ℂ}

theorem Face.outside (H : Face θ d a b Z) (h : Regime d w l)
    (hr : r ∈ widths) (he : e^2 = 1) (hx : Contact r a b e w x) {z : ℂ}
    (ho : ‖stereo z-x‖ < l) (hfar : gain*w < ‖stereo z-x‖) :
    z ∈ Terminal.view θ r (Z r) ↔
      cos r < altitude a 0 (stereo z) ∨ cos r < altitude b 0 (stereo z) := by
  rw [H.mem r hr]
  refine ⟨?_,fun h => h.imp_right Or.inl⟩
  rintro (h₁|h₂|⟨rfl,rfl,h₃⟩)
  · exact Or.inl h₁
  · exact Or.inr h₂
  by_contra! hn
  have ht := norm_triangle (stereo z) x (tip r e)
  have hl := missing hr he (stereo_unit z) h.step
    (by linarith only [ht,hx.close,ho,h.stop,h.control]) h₃ hn.1 hn.2
  have hu := norm_triangle (stereo z) (tip r e) x
  rw [norm_sub_rev (tip r e)] at hu
  unfold gain at hfar
  linarith only [hu,hl,hx.close,hfar,h.small,h.width]

theorem Face.central (H : Face θ d a b Z) (h : Regime d w l)
    (ht : θ ∈ belt) (hr : r ∈ widths) (hx : Contact r a b e w x) {z : ℂ}
    (hnear : ‖stereo z-x‖ ≤ gain*w) :
    (gain^4*w^2 < (altitude a 0 (stereo z)-cos r)/sin r →
      z ∈ Terminal.view θ r (Z r) ∩ Terminal.view θ r ((circle θ).disk r)) ∧
    ((altitude a 0 (stereo z)-cos r)/sin r < -(gain^4*w^2) →
      z ∉ Terminal.view θ r (Z r) ∪ Terminal.view θ r ((circle θ).disk r)) := by
  have hz : ‖stereo z-tip r e‖ ≤ 2000000000000*w :=
    (norm_triangle _ x _).trans (by unfold gain at hnear; linarith only [hnear,hx.close,h.width])
  have ha := abs_le.mp (near_height (stereo_unit z) hz (H.lhs.trans h.small))
  have hb := abs_le.mp (near_height (stereo_unit z) hz (H.rhs.trans h.small))
  have he : (circle θ).disk r = Bow.cap (θ,r) 0 0 := by
    rw [Chart.disk,circle_center,circle_radius,base_disk ht hr]
  have hs := Latitude.widths_sin hr
  have hl : 1/4 ≤ sin r := by
    linarith only [sin_ge_sub_cube (Latitude.widths_pos hr).le,
      pow_le_pow_left₀ (Latitude.widths_pos hr).le hr.2.le 3,hr.1]
  have hv := mul_le_mul_of_nonneg_left hl (sq_nonneg w)
  rw [he,mem_inter_iff,mem_union,H.mem r hr,altitude_view ht hr,zero_angle,
    lt_div_iff₀ hs,div_lt_iff₀ hs]
  unfold gain

  constructor
  · intro hu
    refine ⟨.inl ?_,?_⟩ <;> linarith only [hu,hv,ha.2,sq_nonneg w]
  rintro hu ((hy|hy|⟨_,_,hy⟩)|hy) <;>
    linarith only [hu,hv,ha.1,hb.2,sq_nonneg w,hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Hinge
end

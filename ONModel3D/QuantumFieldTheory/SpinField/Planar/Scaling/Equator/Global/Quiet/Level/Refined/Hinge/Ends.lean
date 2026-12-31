module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Hinge.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Joint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Match the profile at both physical contacts to actual cap frames. -/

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

variable {Z : ℝ → Set ℂ}

theorem Face.shoulder (H : Face θ d a b Z) (h : Regime d w l) (ht : θ ∈ belt)
    (he : e^2 = 1) : Bow.Fan.Shoulder gain θ w l (endpoint θ e) Z (circle θ).disk := by
  refine ⟨0,0,true,by norm_num,by norm_num,?_⟩
  intro r hr
  obtain ⟨x,hx⟩ := meeting hr he (show w ∈ Ioc 0 (1/1000) from
    ⟨h.width,h.control.trans (by norm_num)⟩) (H.lhs.trans h.small) (H.rhs.trans h.small)
  obtain ⟨f,g,hf,hb,hu,hv,hq⟩ := Bow.Shoulder.frames hr true x hx.unit hx.lhs hx.rhs
    (axes (H.lhs.trans h.small) (H.rhs.trans h.small)) h.width h.control
  refine ⟨f,g,?_⟩
  simp only [add_zero]
  rw [hf,project_end ht hr he,norm_sub_rev]
  refine ⟨hx.visible,hx.close.trans ?_,hb,?_,?_⟩
  · unfold gain
    linarith only [h.width]
  · intro y hy hfar
    have hs := hq _ (stereo_unit y) (hy.le.trans (h.stop.trans (by norm_num)))
    have hz := H.outside h hr he hx hy hfar
    rw [hu,hv] at hs
    simp only [Terminal.sign,ite_true,div_pos_iff_of_pos_right
      (Latitude.widths_sin hr),div_lt_iff₀ (Latitude.widths_sin hr),zero_mul,
      sub_pos,sub_neg] at hs
    constructor
    · exact fun h => hz.mpr (hs.1 h)
    intro h ht'
    exact (hz.mp ht').elim (hs.2 h).1.not_gt (hs.2 h).2.not_gt
  intro y hy
  rw [hu]
  exact H.central h ht hr hx hy

theorem Face.ends (H : Face θ d a b Z) (h : Regime d w l) (ht : θ ∈ belt) :
    Ends gain θ w l (circle θ) Z := by
  have ha : (circle θ).start = endpoint θ 1 := by
    funext r
    simp [endpoint,circle,line]
  have hb : (circle θ).finish = endpoint θ (-1) := by
    funext r
    simp [endpoint,circle,line]
  rw [Ends,ha,hb]
  exact ⟨H.shoulder h ht (by norm_num),H.shoulder h ht (by norm_num)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Hinge
end

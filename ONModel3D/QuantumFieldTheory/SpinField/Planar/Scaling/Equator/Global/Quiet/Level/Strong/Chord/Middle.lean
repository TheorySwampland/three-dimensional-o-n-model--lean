module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Stereo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Average
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Put the short central display on the moving circle. A forward
displacement proportional to its thickness divided by the squared
frame size suffices to include the whole display. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Chord

open Biarc Metric Set
open Hinge (Display zone)

variable {p u l r w : ℝ} {z y : ℂ} {f : Frame} {F Y : Set ℂ}

private theorem root_height (hp : p ∈ small) (hu : u ∈ angles)
    (hr : r ∈ Icc (-(p/16)) (p/16)) :
    |value p u (r • Complex.I) + r| ≤ p/16 := by
  have h := (abs_le.mpr hr).trans (by linarith only [hp.1] : p/16 ≤ p)
  rw [value,Complex.smul_im,smul_eq_mul,Complex.I_im,mul_one,sub_add_cancel,
    norm_smul,Complex.norm_I,mul_one,Real.norm_eq_abs,sq_abs,abs_mul,
    abs_of_nonneg (sub_nonneg.mpr ((sq_abs r).symm.le.trans (pow_le_pow_left₀
      (abs_nonneg _) h 2)))]
  have he : r^2 ≤ p^2 := (sq_abs r).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) h 2)
  have hh := mul_le_mul_of_nonneg_right (slope_le hp hu) (sub_nonneg.mpr he)
  linarith only [hh,sq_nonneg r,mul_le_mul_of_nonneg_left (short hp) hp.1.le,hp.1]

theorem middle (hp : p ∈ small) (hu : u ∈ angles) :
    ∃ z : ℂ, Mark p u z ∧ ‖z‖ ≤ p/16 := by
  have h : -(p/16) ≤ p/16 := by linarith only [hp.1]
  have hc : Continuous (fun r : ℝ => value p u (r • Complex.I)) :=
    (continuous_value p u).comp (continuous_id.smul continuous_const)
  have hh : 0 ∈ Icc (value p u ((p/16) • Complex.I))
      (value p u ((-(p/16)) • Complex.I)) := by
    constructor
    · linarith only [(abs_le.mp (root_height hp hu ⟨h,le_rfl⟩)).2]
    linarith only [(abs_le.mp (root_height hp hu ⟨le_rfl,h⟩)).1]
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' h hc.continuousOn hh
  exact ⟨r • Complex.I,⟨hp,hu,he⟩,by
    rw [norm_smul,Complex.norm_I,mul_one,Real.norm_eq_abs]
    exact abs_le.mpr hr⟩

theorem value_bounds (h : Mark p u z) (hy : ‖y‖ ≤ 1)
    (he : (h.frame f).score (-u) (stereo y) ∈ Icc (-w) 0) :
    value p u y ∈ Icc (-(2*w)) 0 := by
  let k := 4*root p u/((4-p^2)*(4+‖y‖^2))
  have hk : 1/2 ≤ k := by
    have hh := base_pos h.size
    unfold k
    rw [le_div_iff₀ (by positivity : 0 < (4-p^2)*(4+‖y‖^2))]
    have hb := mul_le_mul (sub_le_self 4 (sq_nonneg p))
      (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hy 2) 4) (by positivity)
      (by norm_num : (0:ℝ) ≤ 4)
    linarith only [hb,(root_bounds h.size h.angle).1]
  rw [h.score_eq] at he
  change k * value p u y ∈ Icc (-w) 0 at he
  have hn : value p u y ≤ 0 :=
    le_of_not_gt fun h' => he.2.not_gt (mul_pos (by linarith only [hk]) h')
  exact ⟨by linarith only [he.1,mul_le_mul_of_nonpos_right hk hn],hn⟩

def shift (p w : ℝ) := 32*w/p^2

theorem shift_small (hp : p ∈ small) (hw : 0 < w) (hu : w ≤ (1/8192)*(16*p)^2) :
    shift p w ∈ Ioc (0:ℝ) 1 := by
  have he := hp.1
  exact ⟨div_pos (by positivity) (by positivity),(div_le_iff₀ (sq_pos_of_pos he)).mpr
    (by linarith only [hu])⟩

theorem zone_angles (hu : u ∈ Hinge.zone) : u ∈ angles :=
  ⟨by linarith only [hu.1],by linarith only [hu.2]⟩

theorem central_display (h : Mark p u z) (hz : ‖z‖ ≤ p/16)
    (hd : Display (h.frame f) (-u) (16*p) w F Y) (hu : u ∈ Hinge.zone)
    (hs : shift p w ∈ Ioc (0:ℝ) 1) :
    Disjoint (cap p u) Y ∧ Y ⊆ cap p (u+shift p w) ∩ cap p 12 := by
  have hh (y) (hy : y ∈ Y) := central h f hz (hd.localizes hy)
  have hv (y) (hy : y ∈ Y) :=
    value_bounds h (show ‖y‖ ≤ 1 by linarith only [hh y hy,short h.size]) (hd.edge y hy)
  refine ⟨cap_disjoint (fun y hy => (hv y hy).2),fun y hy => ?_⟩
  have he : u+shift p w ∈ angles := by
    constructor <;> linarith only [hu.1,hu.2,hs.1,hs.2]
  refine advance h.size h.angle he (lt_add_of_pos_right _ hs.1) (hh y hy) ?_
  have hp := h.size.1
  have hq : (u+shift p w-u)*p^2 = 32*w := by
    rw [add_sub_cancel_left,shift,div_mul_cancel₀ _ (pow_ne_zero _ hp.ne')]
  linarith only [hq,(hv y hy).1,(hv y hy).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Chord
end

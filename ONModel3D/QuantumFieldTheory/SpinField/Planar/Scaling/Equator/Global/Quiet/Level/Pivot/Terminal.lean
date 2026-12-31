module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Round
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The first step reads the corner of the rotating sector. The
horizontal shoulder sees the original graph. The downward shoulder
sees the circle centred on the pivot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Metric Real Set
open Strong.Edge (coord coord_sq band Shoulder Sides Inner)
open Strong.Taper (real_re real_im band_frame frontier_local)

variable {D W : Set ℂ} {r l s g a : ℝ} {z : ℂ}

def quarter : Circle := ⟨Complex.I,mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

theorem quarter_real (r : ℝ) (z : ℂ) : (coord (r:ℂ) quarter z).re = z.im := by
  simp [coord,quarter]

theorem quarter_imag (r : ℝ) (z : ℂ) : (coord (r:ℂ) quarter z).im = r - z.re := by
  simp [coord,quarter]

theorem edge_sq (r : ℝ) (z : ℂ) :
    ‖z‖^2 - r^2 = dist z (r:ℂ)^2 - 2*r*(r-z.re) := by
  rw [dist_eq_norm]
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

private theorem separated (ha : 0 < a) {y : ℂ}
    (hz : Inner (r:ℂ) 1 a (-1) z) (hy : Inner (r:ℂ) quarter a (-1) y) :
    100*(1/100000)*(24*a) ≤ dist z y := by
  have ht := hy.x.1
  have hu := hz.y
  rw [quarter_real] at ht
  rw [real_im (Complex.ofReal_im _)] at hu
  have hh := Complex.abs_im_le_norm (z-y)
  rw [Complex.sub_im,← dist_eq_norm] at hh
  linarith only [ht,(abs_le.mp hu).1,(abs_le.mp hh).2,ha]

namespace Strip

variable (p : Strip D W r l s g)
include p

theorem end_near (ha : a = r/10000) (hz : dist z (r:ℂ) < 24*a) :
    z ∈ strip D W r l r ↔ z ∈ D ∩ ball 0 r := by
  have hr := p.size.1
  have hw := p.room r ⟨hr,le_rfl⟩ (mem_ball.mpr (hz.trans_le (by linarith only [hr,ha])))
  have hx := (Complex.abs_re_le_norm (z-(r:ℂ))).trans_lt (show ‖z-(r:ℂ)‖ < 24*a by rwa [← dist_eq_norm])
  rw [Complex.sub_re,Complex.ofReal_re] at hx
  by_cases hh : z ∈ ball (0:ℂ) r
  · have hy : z.re ≤ r := (Complex.re_le_norm z).trans (mem_ball_zero_iff.mp hh).le
    rw [p.original hw hh ⟨by linarith only [(abs_lt.mp hx).1,ha,hr],hy⟩,mem_inter_iff,
      and_iff_left hh]
  exact iff_of_false (fun h => hh h.1.2.2) (fun h => hh h.2)

theorem end_left (ha : a = r/10000) (hz : z ∈ band (r:ℂ) 1 a (-1)) :
    z ∈ strip D W r l r ↔ z ∈ D := by
  have hp : 0 < a := by linarith only [ha,p.size.1]
  have ht := band_frame (by norm_num : |(-1:ℝ)| = 1) hp hz
  have hh := hz.1.1
  rw [real_re,Complex.ofReal_re] at hh
  rw [p.end_near ha ht,mem_inter_iff]
  refine and_iff_left (mem_ball_zero_iff.mpr ?_)
  rw [← sq_lt_sq₀ (norm_nonneg _) p.size.1.le]
  rw [← sub_neg,edge_sq]
  have hi : 12*a < r-z.re := by linarith only [hh]
  have hj : 10000*a = r := by linarith only [ha]
  have hk := mul_lt_mul_of_pos_left hi p.size.1
  have hm := congrArg (fun t : ℝ => t*a) hj
  linarith only [pow_le_pow_left₀ dist_nonneg ht.le 2,hk,hm,sq_nonneg a]

theorem end_down (ha : a = r/10000) (hz : z ∈ band (r:ℂ) quarter a (-1)) :
    z ∈ strip D W r l r ↔ z ∈ ball 0 r := by
  have hp : 0 < a := by linarith only [ha,p.size.1]
  have ht := (Collar.bounds (by norm_num : |(-1:ℝ)| = 1) hz).2
  have hh := hz.1.1
  rw [quarter_real] at hh
  rw [p.end_near ha (ht.trans_lt (by linarith only [hp])),mem_inter_iff]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  have hm := mem_ball_zero_iff.mp h
  by_contra hn
  linarith only [p.floor.low _ hn (by linarith only [hm,p.size.1]),hm,ha,hh,hp]

theorem end_branches (ha : a = r/10000) (hz : z ∈ frontier (strip D W r l r))
    (hd : |dist z (r:ℂ) - 15*a| < a) :
    Strong.Edge.Collar (r:ℂ) 1 a (-1) z ∨ Strong.Edge.Collar (r:ℂ) quarter a (-1) z := by
  have hp : 0 < a := by linarith only [ha,p.size.1]
  have hr := p.size.1
  obtain ⟨hl,hu⟩ := abs_lt.mp hd
  have hb : z ∈ ball (r:ℂ) (24*a) := mem_ball.mpr (by linarith only [hu,hp])
  have hf := frontier_local isOpen_ball hb (fun _ h => p.end_near ha (mem_ball.mp h)) hz
  have he : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp
    (closure_ball_subset_closedBall (closure_mono inter_subset_right hf.1))
  have ht := Complex.norm_le_abs_re_add_abs_im (z-(r:ℂ))
  rw [← dist_eq_norm,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    sub_zero,abs_of_nonpos (sub_nonpos.mpr ((Complex.re_le_norm z).trans he)),neg_sub] at ht
  by_cases hn : z ∈ frontier D
  · have hh := p.floor.edge hn (by linarith only [hr,he])
    have hx := (Complex.abs_re_le_norm (z-(r:ℂ)))
    rw [← dist_eq_norm,Complex.sub_re,Complex.ofReal_re] at hx
    left
    constructor
    · rw [real_re,Complex.ofReal_re]
      constructor <;> linarith only [hh,ht,hl,hu,(abs_le.mp hx).1,ha,he,hp]
    rw [real_im (Complex.ofReal_im _)]
    linarith only [hh,ha,he,hp]
  have hk := (frontier_inter_subset D (ball 0 r) hf).resolve_left fun h => hn h.1
  have hD : z ∈ D := interior_subset (by_contra fun h => hn ⟨hk.1,h⟩)
  have hh := p.floor.high z hD (by linarith only [hr,he])
  have he' := mem_sphere.mp (frontier_ball_subset_sphere hk.2)
  rw [dist_zero_right] at he'
  have hi : r-z.re ≤ a/2 := by
    have h₁ : dist z (r:ℂ) ≤ 16*a := by linarith only [hu]
    have h₂ := edge_sq r z
    rw [he'] at h₂
    apply le_of_mul_le_mul_left _ hr
    have h₃ : r*a = 10000*a*a := by rw [show r = 10000*a by linarith only [ha]]
    linarith only [h₃,h₂,pow_le_pow_left₀ dist_nonneg h₁ 2,sq_nonneg a]
  have hv := Complex.abs_im_le_norm (z-(r:ℂ))
  rw [← dist_eq_norm,Complex.sub_im,Complex.ofReal_im,sub_zero] at hv
  right
  constructor
  · rw [quarter_real]
    rcases le_total 0 z.im with h|h
    · rw [abs_of_nonneg h] at ht
      exfalso
      linarith only [hp,ha,hh,ht,hl,hi,he]
    rw [abs_of_nonpos h] at ht
    constructor <;> linarith only [hi,ht,hl,hu,(abs_le.mp hv).1,hp]
  rw [quarter_imag,abs_of_nonneg (sub_nonneg.mpr ((Complex.re_le_norm z).trans he))]
  linarith only [hp,hi]

theorem end_pair (ha : a = r/10000)
    (hh : Nonempty (Shoulder D (r:ℂ) 1 a (-1))) :
    ∃ g' : Collar.Pair (strip D W r l r) (r:ℂ) (24*a), g'.cross.points.Nonempty := by
  have hp : 0 < a := by linarith only [ha,p.size.1]
  have ht : coord (r:ℂ) quarter 0 = (r:ℂ)*Complex.I := by
    apply Complex.ext
    · rw [quarter_real,Complex.zero_im,Complex.mul_re,Complex.I_re,Complex.ofReal_im]; ring
    rw [quarter_imag,Complex.zero_re,Complex.mul_im,Complex.I_im,Complex.ofReal_im,Complex.ofReal_re]; ring
  have hd : strip D W r l r ∩ band (r:ℂ) quarter a (-1) =
      ball 0 r ∩ band (r:ℂ) quarter a (-1) := by
    ext z
    exact and_congr_left (fun h => p.end_down ha h)
  obtain ⟨a₁⟩ := shoulder_change (N := strip D W r l r) hh (fun _ => p.end_left ha)
  obtain ⟨a₂⟩ := Collar.round_shoulder (N := strip D W r l r) ht hp (by linarith only [ha,hp])
    (by norm_num : |(-1:ℝ)| = 1) (.inl hd)
  exact Collar.marked_pair a₁ a₂ (p.strip_open _) hp (by norm_num) (by norm_num)
    (fun _ => p.end_branches ha) (fun _ _ => separated hp)

end Strip
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end

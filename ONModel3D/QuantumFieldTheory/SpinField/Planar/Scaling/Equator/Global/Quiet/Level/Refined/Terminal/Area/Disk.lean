module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Shoulder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Stereo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fit the spherical frame between the changing set and the common physical window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Area

open Set Metric Biarc
open Latitude (belt widths)
open Refined.Cell (envelope)
open Loop (patch)
open Loop.Ratio (radius)
open scoped Pointwise

variable {A h L l a b s C R θ κ : ℝ} {p z y : ℂ} {f k : Frame}
    {F E U V W : Set ℂ} {n : ℕ}

theorem distance (hy : ‖y‖ ≤ 6) (hz : ‖z‖ ≤ 6) :
    dist y z ≤ 10*‖stereo y - stereo z‖ := by
  have hm := mul_le_mul (show 4+‖y‖^2 ≤ 40 by nlinarith [norm_nonneg y])
    (show 4+‖z‖^2 ≤ 40 by nlinarith [norm_nonneg z]) (by positivity) (by norm_num)
  rw [dist_eq_norm,← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,
    Strong.Chord.distance_sq,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg ‖y-z‖)]

theorem disks (hx : Shoulder C h l a b z U V f k)
    (hL : L ∈ Ioc (0:ℝ) (1/10^80)) (hc : C*h ≤ L/2)
    (hp : E \ F ⊆ closedBall p (2*L)) (hz : E \ F ⊆ closedBall z (C*h))
    (hne : (E \ F).Nonempty) :
    closure (E \ F) ⊆ f.disk (2*L) ∧ f.disk (2*L) ⊆ ball p (1000*L) := by
  obtain ⟨w,hw⟩ := hne
  have hv : -(3/4:ℝ) ≤ f.base 0 := by linarith only [hx.visible]
  have h₀ := hx.close
  have hb := stereo_bound hv (h₀.trans (by linarith only [hc,hL.2]))
  constructor
  · intro y hy
    have hd := mem_closedBall.mp (closure_minimal hz isClosed_closedBall hy)
    rw [dist_eq_norm] at hd
    change ‖stereo y - f.base‖ < 2*L
    exact (norm_sub_le_norm_sub_add_norm_sub _ (stereo z) _).trans_lt (by
      linarith only [Strong.Chord.contract y z,hd,h₀,hc,hL.1])
  intro y hy
  change ‖stereo y - f.base‖ < 2*L at hy
  have ht := stereo_bound hv (hy.le.trans (by linarith only [hL.2]))
  have hu := distance ht.le hb.le
  rw [mem_ball]
  have hh := norm_sub_le_norm_sub_add_norm_sub (stereo y) f.base (stereo z)
  rw [norm_sub_rev f.base] at hh
  linarith only [hu,hh,hy,h₀,hc,hL.1,dist_triangle y z p,dist_triangle z w p,
    mem_closedBall.mp (hp hw),dist_comm z w,mem_closedBall.mp (hz hw)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Area
end

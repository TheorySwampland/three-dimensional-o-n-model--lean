module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Wedge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Hemisphere
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Actual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The physical disk conjugation preserves the open half plane.
The resulting wedge reversal gives the first horizontal direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone

open UniqueCFT.Geometry.Wedge (Point Translation Motion boost conjugate)
open UniqueCFT.Modular.Inclusion (Ground boostAt boostAt_eq)
open UniqueCFT.Diamond.Domain (TubeAxis)
open UniqueCFT.Entropy.Pressure (heat)
open Thermal.Dose.Transport.Physical (inversion scaling disk heats)
open Axis.Dilation (Space Speed Continues along along_apply unit)
open Real (exp log)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    {A B : TubeAxis H} {u v : Point} {s t r : ℝ}

open Equator.Quiet.Level.Disk (cut_plane)
open Equator.Quiet.Level.Corner (circle flip_eq flip_twice Circles)
open UniqueCFT.Geometry.Pulse (above)
open UniqueCFT.Modular.Inclusion (StandardAt mirror)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open Thermal.Dose.Transport.Physical (develop_disc unitRadial)
open Metric

private theorem circle_preserves : circle 0 1 '' above 0 = above 0 := by
  have hm (z : ℂ) (hz : z ∈ above 0) : circle 0 1 z ∈ above 0 := by
    have hz₀ : z ≠ 0 := by
      intro he
      subst z
      exact lt_irrefl (0:ℝ) hz
    change 0 < (circle 0 1 z).im
    rw [circle,zero_add,sub_zero,one_pow,one_smul,flip_eq,Complex.smul_im,smul_eq_mul]
    exact mul_pos (inv_pos.mpr (pow_pos (norm_pos_iff.mpr hz₀) _)) hz
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr hm) ?_
  intro z hz
  refine ⟨_,hm z hz,?_⟩
  simp only [circle,zero_add,sub_zero,one_pow,one_smul,flip_twice]

variable (h : Speed G T)

theorem wedge_preserved (hc : Circles G) :
    (inversion h).image (G.net.cut 0) = G.net.cut 0 := by
  have hd : planeNet G.net (ball 0 1) = disk G 1 := by
    rw [planeNet_open _ isOpen_ball,disk,← develop_disc]
    rfl
  have he : ∃ k : StandardAt (planeNet G.net (ball 0 1)) G.vacuum,
      (mirror k).image (G.net.cut 0) = G.net.cut 0 := by
    obtain ⟨k,hk⟩ := hc 0 1 one_pos
    refine ⟨k,?_⟩
    have ho : IsOpen (above 0) := isOpen_lt continuous_const Complex.continuous_im
    have hz : (0:ℂ) ∉ above 0 := lt_irrefl (0:ℝ)
    rw [cut_plane,hk _ ho hz,circle_preserves]
  rw [hd] at he
  obtain ⟨_,hw⟩ := he
  exact hw

theorem base_direction (S : Space G T V) (hc : Circles G)
    (hl : Levels (unitRadial (inversion h) (scaling h) (heat S.clock)))
    (ha : Continues A (along T plusRay)) (hb : Continues B (along T minusRay)) :
    Direction (inversion h) (scaling h) (heat S.clock) (heat A) (heat B) := by
  have hf := split_clock ha hb (C := S.clock) (by rw [ray_sum]; exact S.clock_continues)
  have hw := (wedge_boosts S h (wedge_preserved h hc) ha hb).commutes (heats h S) hf
  exact ⟨heats h S,hl,hf,scales_heat S h ha,scales_heat S h hb,hw,opposite_commutes hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone
end

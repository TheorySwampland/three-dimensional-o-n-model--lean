module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Guide.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Rigid.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Stereo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Score
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The full inflated planar disk misses the outgoing pole. On the
return path only the chordal distance to the local north is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Guide

open Set Metric Real Biarc
open Bow.Fan (Chart Wide Sweep radialSize)
open Latitude (widths belt)
open Portal (place)
open scoped Pointwise RealInnerProductSpace

variable {a b C h s r j θ : ℝ} {X Y : ℝ → Set ℂ} {g : Chart}
    {F : ℂ} {Q : Portal.Rigid}

variable {o : ℝ}

theorem safe (hs : s ∈ widths) (ha : a ∈ Ioc 0 (1/10^20:ℝ))
    (ho : 0 < o) (hl : o*g.radius r ≤ 63/100) (hu : o ≤ 8)
    (hf : dist F (g.center r) ≤ g.radius r + 1/1000) (hq : Q (Portal.lift o F) = place a) :
    Rigid.Safe (Q.trans (turn s)) (o • ball (g.center r) (g.radius r+1/1000)) := by
  refine ⟨1/10,by norm_num,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have hi := (dist_triangle z (g.center r) F).trans
    (add_le_add (mem_ball.mp hz).le ((dist_comm _ _).le.trans hf))
  have hn := Strong.Chord.contract (o • z) (o • F)
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg ho.le,← dist_eq_norm z F] at hn
  have hm := component (turn s (Q (Portal.lift o z)) - turn s (Q (Portal.lift o F))) 0
  rw [PiLp.sub_apply,← map_sub,(turn s).norm_map,← map_sub,Q.norm_map] at hm
  have ht := hm.trans hn
  rw [hq,place] at ht
  change -1+1/10 ≤ turn s (Q (Portal.lift o z)) 0
  linarith only [(abs_le.mp ht).1,height hs ha (-a),mul_le_mul_of_nonneg_left hi ho.le,hl,hu]

theorem close (ha : a ∈ Ioc 0 (1/10^20:ℝ)) : ‖place a-north‖ ≤ 1/10 := by
  have hp : Pencil.Small a := ⟨ha.1,by linarith only [ha.2]⟩
  have hn : ‖north‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,← real_inner_self_eq_norm_sq,
      north_inner,north,triple_zero,one_pow]
  have hf : ‖place a‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,← real_inner_self_eq_norm_sq,
      dot,Matrix.vec3_dotProduct,place,triple_zero,triple_one,triple_two]
    linarith only [show √(1-a^2)^2 = _ from hp.level_sq]
  have hh := chord hn hf
  rw [north_inner,place,triple_zero] at hh
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num),place]
  linarith only [hh,show 999/1000 ≤ √(1-a^2) from hp.level_bounds.1]

theorem inverse_bound (ha : a ∈ Ioc 0 (1/10^20:ℝ))
    (hf : ‖o • F‖ ≤ 1) (hq : Q (Portal.lift o F) = place a) {x : Space}
    (hx : ‖x-north‖ ≤ 6/5) : -(99/100:ℝ) ≤ Q.symm x 0 := by
  have h₁ : 1/2 ≤ Portal.lift o F 0 := by
    rw [Portal.lift,stereo_zero,le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hf 2]
  have h₂ := dist_triangle x north (place a)
  rw [dist_comm north (place a)] at h₂
  simp only [dist_eq_norm] at h₂
  have h₃ := component (Q.symm x - Portal.lift o F) 0
  rw [PiLp.sub_apply,← Q.norm_map (Q.symm x - Portal.lift o F),map_sub,Q.apply_symm_apply,hq] at h₃
  linarith only [h₁,h₂,(abs_le.mp h₃).1,close ha,hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Guide
end

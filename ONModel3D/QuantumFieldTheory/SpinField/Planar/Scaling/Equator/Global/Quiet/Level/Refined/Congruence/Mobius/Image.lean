module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Mobius.Bounds
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! A normalized frame is an actual ball with a fixed margin on each side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence.Mobius

open Metric Real Set
open scoped ComplexConjugate Topology Pointwise

variable {a b k r s t θ α : ℝ} {z w c d : ℂ}

namespace Small

variable (h : Small a b)
include h

theorem center_zero (hr : r ∈ Icc (27/10:ℝ) (7/2)) :
    ‖center a b 0 r‖ ≤ 1/50 := by
  have hr' : r ∈ Ioc (0:ℝ) 12 :=
    ⟨lt_of_lt_of_le (by norm_num) hr.1,hr.2.trans (by norm_num)⟩
  have hs := (h.scale_bound (c := 0) (by norm_num) hr').1
  have hp : 0 < scale b 0 r := lt_of_lt_of_le (by norm_num) hs
  rw [center,norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,div_le_iff₀ hp,offset,
    mul_zero,add_zero,map_one,one_mul,zero_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr'.1]
  have he := mul_le_mul (pow_le_pow_left₀ hr'.1.le hr.2 2) h.slope (abs_nonneg _) (by norm_num)
  linarith only [h.offset_le,hs,he]

theorem surrounds (hr : r ∈ Icc (27/10:ℝ) (7/2)) :
    ball (0:ℂ) (5/2) ⊆ map a b '' ball 0 r ∧ map a b '' ball 0 r ⊆ ball 0 4 := by
  constructor
  · intro z hz
    have hh := mem_ball_zero_iff.mp hz
    have he : ‖z‖ ≤ 5 := hh.le.trans (by norm_num)
    exact ⟨map (-a) (-b) z,mem_ball_zero_iff.mpr
      (by linarith only [h.neg.norm_le he,hh,hr.1]),by simpa only [neg_neg] using h.neg.undo he⟩
  rintro _ ⟨z,hz,rfl⟩
  have hh := mem_ball_zero_iff.mp hz
  have he : ‖z‖ ≤ 5 := hh.le.trans (hr.2.trans (by norm_num))
  exact mem_ball_zero_iff.mpr (by linarith only [h.norm_le he,hh,hr.2])

theorem image (hr : r ∈ Icc (27/10:ℝ) (7/2)) :
    ∃ c : ℂ, ∃ u : ℝ, 0 < u ∧ map a b '' ball 0 r = ball c u := by
  have hr' : r ∈ Ioc (0:ℝ) 12 :=
    ⟨lt_of_lt_of_le (by norm_num) hr.1,hr.2.trans (by norm_num)⟩
  let c := center (-a) (-b) 0 r
  let u := size (-a) (-b) 0 r
  have h₁ : ‖c‖ ≤ 1/50 := h.neg.center_zero hr
  have h₂ : 95/100*r ≤ u ∧ u ≤ 105/100*r := h.neg.size_bound (by norm_num) hr'
  refine ⟨c,u,lt_of_lt_of_le (mul_pos (by norm_num) hr'.1) h₂.1,Subset.antisymm ?_ ?_⟩
  · rintro y ⟨z,hz,rfl⟩
    have hv := mem_ball_zero_iff.mp ((h.surrounds hr).2 (mem_image_of_mem _ hz))
    exact (h.neg.pull (by norm_num) hr' (hv.le.trans (by norm_num))).mp (by
      rwa [h.undo ((mem_ball_zero_iff.mp hz).le.trans (hr.2.trans (by norm_num)))])
  intro y hy
  have hh : ‖y‖ ≤ 5 := by
    rw [mem_ball,dist_eq_norm] at hy
    linarith only [norm_sub_norm_le y c,hy,h₂.2,h₁,hr.2]
  exact ⟨map (-a) (-b) y,(h.neg.pull (by norm_num) hr' (hh.trans (by norm_num))).mpr hy,
    by simpa only [neg_neg] using h.neg.undo hh⟩

end Small

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence.Mobius
end

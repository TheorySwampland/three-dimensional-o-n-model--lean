module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Parameter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both circles advance at comparable rates. The curvatures stay
separated and the original pair is recovered at time zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc

open Real Set

variable {p : ℝ × ℝ} {w t u : ℝ}

theorem pair_zero (w : ℝ) (p : ℝ × ℝ) : pair w 0 p = p := by
  simp only [pair,clock_zero,add_zero]

theorem clock_bounds (hp : p ∈ launch) (hw : w ∈ small) (ht : t ∈ small) :
    t/2 ≤ clock p w t ∧ clock p w t ≤ 2*t := by
  obtain ⟨h₁,h₂⟩ := denominator hp hw ht
  have hl : 0 < 1+t*ratio p w := lt_of_lt_of_le (by norm_num) h₁
  rw [clock,le_div_iff₀ hl,div_le_iff₀ hl]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₂ ht.1]
  · linarith only [mul_le_mul_of_nonneg_left h₁ ht.1]

theorem clock_increase (hp : p ∈ launch) (hw : w ∈ small) (ht : t ∈ small)
    (hu : u ∈ small) (htu : t ≤ u) :
    (u-t)/4 ≤ clock p w u - clock p w t ∧ clock p w u - clock p w t ≤ 4*(u-t) := by
  obtain ⟨h₁,h₂⟩ := denominator hp hw ht
  obtain ⟨h₃,h₄⟩ := denominator hp hw hu
  have ht' : 0 < 1+t*ratio p w := lt_of_lt_of_le (by norm_num) h₁
  have hu' : 0 < 1+u*ratio p w := lt_of_lt_of_le (by norm_num) h₃
  have he : clock p w u - clock p w t =
      (u-t)/((1+t*ratio p w)*(1+u*ratio p w)) := by
    unfold clock
    rw [div_sub_div _ _ hu'.ne' ht'.ne',mul_comm (1+u*ratio p w) (1+t*ratio p w)]
    congr 1
    ring
  rw [he,le_div_iff₀ (mul_pos ht' hu'),div_le_iff₀ (mul_pos ht' hu')]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (mul_le_mul h₂ h₄ hu'.le (by norm_num))
      (sub_nonneg.mpr htu)]
  · linarith only [mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₃ (by norm_num) ht'.le)
      (sub_nonneg.mpr htu)]

theorem pair_gap (hp : p ∈ launch) (hw : w ∈ small) (ht : t ∈ small) :
    1/5 ≤ |(pair w t p).1 - (pair w t p).2| := by
  have h := clock_bounds hp hw ht
  have he := abs_sub_abs_le_abs_sub (p.1-p.2) ((p.1+t)-(p.2+clock p w t))
  have hf : |(p.1-p.2) - ((p.1+t)-(p.2+clock p w t))| ≤ t :=
    abs_le.mpr ⟨by linarith only [ht.1,h.1],by linarith only [h.2]⟩
  change 1/5 ≤ |(p.1+t)-(p.2+clock p w t)|
  linarith only [he,hf,hp.2.2,ht.2]

theorem pair_ne (hp : p ∈ launch) (hw : w ∈ small) (ht : t ∈ small) :
    (pair w t p).1 - (pair w t p).2 ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le (by norm_num) (pair_gap hp hw ht))

theorem pair_bounds (hp : p ∈ launch) (hw : w ∈ small) (ht : t ∈ small) :
    |(pair w t p).1| ≤ 11 ∧ |(pair w t p).2| ≤ 11 := by
  have h := clock_bounds hp hw ht
  have hl : 0 ≤ clock p w t := (div_nonneg ht.1 zero_le_two).trans h.1
  have h₁ := add_le_add hp.1 (abs_of_nonneg ht.1).le
  have h₂ := add_le_add hp.2.1 (abs_of_nonneg hl).le
  exact ⟨(abs_add_le ..).trans (h₁.trans (by linarith only [ht.2])),
    (abs_add_le ..).trans (h₂.trans (by linarith only [h.2,ht.2]))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc
end

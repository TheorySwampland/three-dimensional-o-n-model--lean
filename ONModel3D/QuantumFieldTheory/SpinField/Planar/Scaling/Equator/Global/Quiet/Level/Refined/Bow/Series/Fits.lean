module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Series.Width
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Verify the cutting hypotheses once for all levels.
The tolerance is chosen only from the power governing the depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Series

open Real Set

variable {m j k B : ℕ} {h β μ : ℝ}

def small := (1/1000000000000000000000000 : ℝ)^2

theorem small_pos : 0 < small := by norm_num [small]

theorem fine (hh : h ∈ Ioc (0:ℝ) small) :
    h ∈ Ioc (0:ℝ) (1/16) ∧ √h ≤ (1/1000000000000000000000000:ℝ) :=
  ⟨⟨hh.1,hh.2.trans (by norm_num [small])⟩,sqrt_le_iff.mpr ⟨by norm_num,hh.2⟩⟩

theorem cube (hb : β ∈ Ioc (0:ℝ) 1) (hs : √β ≤ 1/100000000)
    (hm : 1/(m:ℝ) < 1/10) :
    Fan.width m β ^ 3 ≤ β^2/100000000 := by
  have hp := hb.1
  rw [Fan.width,← rpow_mul_natCast hp.le]
  refine (rpow_le_rpow_of_exponent_ge hp hb.2
    (show 2+(1:ℝ)/2 ≤ (1-1/(m:ℝ))*(↑(3:ℕ)) by push_cast; linarith only [hm])).trans ?_
  rw [rpow_add hp,rpow_two,← sqrt_eq_rpow]
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg β)]

theorem fits (hh : h ∈ Ioc (0:ℝ) small) (hk : h^B/2 ≤ 2*π/(2:ℝ)^k)
    (hj : j ≤ k) (hu : μ ∈ Ioo 0 (tolerance B)) (hp : 0 < 1/(m:ℝ))
    (he : 1/(m:ℝ) < μ) (hm : 1/(m:ℝ) < 1/10) :
    let t := Fan.width m (h/(2:ℝ)^j)
    Fits (h/(2:ℝ)^j) t (clearance j) ∧ t^(1-μ) ≤ clearance j := by
  obtain ⟨ht,hl⟩ := fine hh
  have he' := div_le_self hh.1.le (show 1 ≤ (2:ℝ)^j from one_le_pow₀ (by norm_num))
  have hv : h/(2:ℝ)^j ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos hh.1 (by positivity),by linarith only [he',ht.2]⟩
  have hw := shoulder ht hk hj (show 1-2*tolerance B ≤ 1-1/(m:ℝ) by
    linarith only [he,hu.2,tolerance_pos B])
  dsimp only
  refine ⟨⟨?_,?_,cube hv ((sqrt_le_sqrt he').trans (hl.trans (by norm_num))) hm⟩,?_⟩
  · calc
      _ = (h/(2:ℝ)^j) ^ (1:ℝ) := (rpow_one _).symm
      _ ≤ _ := rpow_le_rpow_of_exponent_ge hv.1 hv.2 (sub_le_self _ hp.le)
  · refine (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 100*1000000000000)).trans ?_
    unfold clearance
    field_simp
    linarith only [hl]
  rw [Fan.width,← rpow_mul hv.1.le]
  exact (shoulder ht hk hj (show 1-2*tolerance B ≤ (1-1/(m:ℝ))*(1-μ) by
    linarith only [he,hu.2,mul_pos hp hu.1])).trans
      (div_le_div_of_nonneg_right (hl.trans (by norm_num)) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Series
end

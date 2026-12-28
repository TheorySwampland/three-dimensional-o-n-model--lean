module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Primary.Ground

/-! Once the translated states lie on a line, a known scale fixes
its square root too. Positivity of the coefficient comes from one
further square root, without a sign convention for the line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Primary

open Filter Real
open Selection.Threshold (Fiber)
open Mixing (RegularHeat)
open Delete.Exterior (Motion System)
open Cross.Ratio (step Meet)

variable {ι : Type*} {l : Filter ι} [l.NeBot] {N : ι → ℕ} {P : Fiber}
  [CompleteSpace P.E] {A : Frame P l} {G : Motion P} {t b d : ℝ} {J : ℕ} {x : P.E}
  (h : System A G N J b) (hn : Tendsto N l atTop) (hh : RegularHeat P)
include h hn hh

theorem meet (ht : 1 < t) : Meet G d x 1 t ↔ flow G t x = t^(-d) • x := by
  have ht' := zero_lt_one.trans ht
  have he : 1+(t-1) = t := add_sub_cancel ..
  have hm : Meet G d x 1 t ↔ step G (t-1) (G.orbit d x 1) = G.orbit d x t := by
    constructor
    · intro hr
      have hu := Ratio.later h hn hh one_pos (sub_pos.mpr ht) (d := d) (x := x) (by rwa [he])
      rwa [he] at hu
    intro hr
    have hu := Ratio.earlier h hn hh one_pos (sub_pos.mpr ht) (d := d) (x := x) (by rwa [he])
    rwa [he] at hu
  conv_rhs => rw [← (Ratio.scale_injective G ht').eq_iff,back G ht',map_smul]
  rw [hm,G.one,map_smul,
    Motion.orbit,Real.mul_rpow (by norm_num) ht'.le,← smul_smul]
  exact (smul_right_injective _ (rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).ne').eq_iff

theorem root (hx : x ≠ 0) (hs : ∀ t > (1:ℝ), ∃ c : ℝ, flow G t x = c • x)
    (ht : 1 < t) (he : Meet G d x 1 (t*t)) : Meet G d x 1 t := by
  have ht' := zero_lt_one.trans ht
  have hr : 1 < √t := by simpa only [sqrt_one] using Real.sqrt_lt_sqrt zero_le_one ht
  obtain ⟨c,hc⟩ := hs _ hr
  have hu : flow G t x = c^2 • x := by
    rw [← Real.mul_self_sqrt ht'.le,← product h hn hh hr hr,hc,map_smul,hc,smul_smul,sq]
  have hd := (meet h hn hh (one_lt_mul_of_lt_of_le ht ht.le)).mp he
  rw [← product h hn hh ht ht,hu,map_smul,hu,smul_smul,Real.mul_rpow ht'.le ht'.le] at hd
  have hb := smul_left_injective ℝ hx hd
  have hm := (sq_eq_sq₀ (sq_nonneg c) (Real.rpow_nonneg ht'.le (-d))).mp
    (by simpa only [sq] using hb)
  exact (meet h hn hh ht).mpr (hm ▸ hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Primary
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Wall.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Wall.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Lift.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cell radii give the ring power and a summable displacement bound for fine alarms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Wall

open MeasureTheory
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {ℓ n r t M l : ℕ} {b d g K : ℝ}

theorem Scales.ring (h : Scales ν ℓ n b d K) (hb : 3 < b) (hK : 0 ≤ K)
    (hd : 0 < d) (hd' : d ≤ 1) (hg : g ≤ 1/1000)
    (hr : 1 ≤ r) (ht : t ≤ n) (hgap : (r:ℝ) ≤ d^(1/100:ℝ)*t) :
    Split ν (width ℓ*r) (width ℓ*t) (d^(-(1/40:ℝ))) (K*d^(20*g)) := by
  have hrt : r ≤ t := Nat.cast_le.mp
    (hgap.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (Real.rpow_le_one hd.le hd' (by norm_num))))
  have ht₀ : (0:ℝ) < t := Nat.cast_pos.mpr (hr.trans hrt)
  refine (h r t hr hrt ht).mono le_rfl (mul_le_mul_of_nonneg_left ?_ hK)
  refine (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ ht₀).mpr hgap)
    (show 0 ≤ b by linarith only [hb])).trans ?_
  rw [← Real.rpow_mul hd.le]
  exact Real.rpow_le_rpow_of_exponent_ge hd hd' (by linarith only [hg,hb])

theorem reach_price (hb : 3 < b) (hb' : b ≤ 4) (hd : 0 < d) (hd' : d ≤ 1)
    (hg : 0 < g) (hg' : 500000*g ≤ b-3) (z : Site)
    (hw : d^(-(1/5000:ℝ)) ≤ width M)
    (hl : 256*((l:ℝ)+1) ≤ d^(-g)) (ht : (t:ℝ) ≤ d^(-g)) :
    ((t:ℝ)/Lift.reach M l z)^b ≤ d^(20*g)*decay b z := by
  have h₀ : 0 < (Lift.reach M l z:ℝ) :=
    Nat.cast_pos.mpr ((width_pos M).trans_le (Lift.reach_lower _ _ _))
  refine le_trans (decay_factor hb hb' hg hg' hd hd' z (by positivity) ?_ ?_)
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hd hd' (by linarith only [hg]))
      (decay_nonneg _ _))
  · refine (div_le_div₀ (by positivity) ht (Real.rpow_pos_of_pos hd _)
      (hw.trans (Nat.cast_le.mpr (Lift.reach_lower M l z)))).trans_eq ?_
    rw [← Real.rpow_sub hd,show -g- -(1/5000:ℝ) = 1/5000-g by ring]
  · rw [div_mul_eq_mul_div,div_le_iff₀ h₀]
    refine (mul_le_mul ht (Lift.reach_cover M l z) (by positivity) (by positivity)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ h₀.le
    refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ d^(-g))).trans_eq ?_
    rw [← Real.rpow_add hd,show -g + -g = -(2*g) by ring]

theorem Scales.alarm (h : Scales ν ℓ n b d K) (hb : 3 < b) (hb' : b ≤ 4) (hK : 0 ≤ K)
    (hd : 0 < d) (hd' : d ≤ 1) (hg : 0 < g) (hg' : 500000*g ≤ b-3) {z : Site}
    (hz : z ∈ box n) (hw : d^(-(1/5000:ℝ)) ≤ width M) (hn : width M ≤ n)
    (hl : 256*((l:ℝ)+1) ≤ d^(-g)) (ht : (t:ℝ) ≤ d^(-g)) (ht₀ : 1 ≤ t) (ht' : t ≤ width M) :
    Split ν (width ℓ*t) (width ℓ*Lift.reach M l z) (d^(-(1/40:ℝ))) (K*(d^(20*g)*decay b z)) :=
  (h _ _ ht₀ (ht'.trans (Lift.reach_lower M l z)) (Lift.reach_upper hn hz l)).mono le_rfl
    (mul_le_mul_of_nonneg_left (reach_price hb hb' hd hd' hg hg' z hw hl ht) hK)

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end

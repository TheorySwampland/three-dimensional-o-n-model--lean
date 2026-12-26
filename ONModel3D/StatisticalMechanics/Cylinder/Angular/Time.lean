module

public import ONModel3D.StatisticalMechanics.Cylinder.Angular.Gain
public import ONModel3D.StatisticalMechanics.Cylinder.Chart.Exterior
public import Mathlib.Data.Nat.Sqrt

/-! At even widths the half-time is exact. The integer square-root
step is positive and asymptotically negligible on that time scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular

open MeasureTheory Filter
open Direction (layerMean)
open Cylinder.Frame (normal)
open Shape (widths d)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ μ : ℝ} {R j m : ℕ}

theorem step_pos (L : ℕ+) : 0 < step L := Nat.sqrt_pos.mpr L.pos

theorem half_time (hL : Even L.val) (hR : 0 < R) :
    0 < time L R ∧ (time L R : ℝ) = R * (L.val : ℝ)/2 := by
  obtain ⟨m,hm,he⟩ := Shape.time hL hR
  have he' : time L R = m := by
    rw [time,he,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [he']
  exact ⟨hm,(eq_div_iff two_ne_zero).mpr (by rw [mul_comm]; exact_mod_cast he.symm)⟩

theorem step_le (L : ℕ+) : (step L : ℝ) ≤ Real.sqrt L.val := by
  rw [Real.le_sqrt (by positivity) (by positivity)]
  exact_mod_cast Nat.sqrt_le' L.val

theorem time_ratio (hR : 0 < R) :
    Tendsto (fun L => (step L : ℝ) / time L R) widths (𝓝 0) := by
  have ht : Tendsto (fun L : ℕ+ => (Real.sqrt L.val)⁻¹ * (2/(R:ℝ))) widths (𝓝 0) := by
    simpa using ((Chart.sqrt_limit.mono_left Shape.widths_le).inv_tendsto_atTop.mul_const
      (2/(R:ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [Shape.even] with L hL
  have hm := half_time hL hR
  have hp := Shape.width_pos L
  refine (div_le_div_of_nonneg_right (step_le L) (Nat.cast_nonneg _)).trans_eq ?_
  rw [hm.2]
  have hs := Real.sqrt_pos.mpr hp
  field_simp
  nlinarith only [Real.sq_sqrt hp.le]

theorem eventually_grid (hR : 0 < R) :
    ∀ᶠ L in widths, step L ≤ time L R := by
  filter_upwards [Shape.even,(time_ratio hR).eventually_lt_const one_pos] with L hL h
  exact Nat.cast_le.mp ((div_lt_one (by exact_mod_cast (half_time hL hR).1 :
    0 < (time L R : ℝ))).mp h).le

theorem shift_limit (hR : 0 < R) :
    Tendsto (fun L => shift (time L R) (step L)) widths (𝓝 2) := by
  simpa only [shift,sub_zero] using (time_ratio hR).const_sub 2

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular
end

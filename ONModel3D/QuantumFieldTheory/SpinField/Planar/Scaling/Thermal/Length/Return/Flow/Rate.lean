module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Flow.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers
import Mathlib.Analysis.Real.Sqrt

/-! The same returning slope controls both ends. The penultimate
rate at the far point is the second rate at the origin. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Flow

open Collision
open FirstZero.Orbit (Cycle unitReading)
open Layers (slope_bound_at slope_highest_at)
open Collision.Descent (rate rate_penultimate rate_top)

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {q : Cycle}

variable (h : SelectedAt ν S z μ Γ q)
include h

/-- When the second charge vanishes, the two-mark contact tends
to zero for each sufficiently late finite family of radii. -/
theorem slope_zero_at (hz : unitReading μ 2 = 0) : slopeAt q ν z Γ = 0 := by
  have ht := Layers.mix_cap_at h zero_lt_one [true, true] [false, false] hz
  exact tendsto_nhds_unique (Layers.contact_mix_at h) ht

/-- The slope also identifies the terminal degree in the boundary
case of a single charge. -/
theorem slope_degree_at {d : ℕ} (hd : Terminal.Degree (unitReading μ) d) :
    slopeAt q ν z Γ = 2 * (1 - (d : ℝ)⁻¹) := by
  by_cases hk : 2 ≤ d
  · exact slope_highest_at h hd hk
  have h₁ : d = 1 := le_antisymm (Nat.lt_succ_iff.mp (not_le.mp hk)) hd.pos
  rw [slope_zero_at h (hd.zero 2 (not_le.mp hk)), h₁]
  norm_num

theorem origin_rates_at : RatesAt q ν z Γ (unitReading μ) false 0 (slopeAt q ν z Γ) 0 where
  nonneg := (slope_bound_at h).1
  upper := (slope_bound_at h).2.le
  low hp := Layers.zero_at h hp
  mid hp := Layers.first_at h hp
  high hp := Layers.second_at h hp
  excess := Or.inl rfl

theorem tip_rates_at {k : ℕ} (hd : Terminal.Degree (unitReading μ) (k+2)) :
    RatesAt q ν z Γ (unitReading μ) true k (slopeAt q ν z Γ) (rate (k+2) k) := by
  have hk : 2 ≤ k+2 := by omega
  have hm : rate (k+2) (k+1) = slopeAt q ν z Γ :=
    (rate_penultimate hk).trans (slope_degree_at h hd).symm
  obtain ⟨hn, he⟩ := slope_bound_at h
  refine ⟨hn, he.le, ?_, ?_, ?_, Or.inr (hd.zero _ (by omega))⟩
  · exact fun hp => Layers.highest_at h hp hd hk (by omega)
  · intro c hp
    change Layers.LowersAt q ν z Γ c (k+1) (slopeAt q ν z Γ)
    rw [← hm]
    exact Layers.highest_at h hp hd hk (by omega)
  · intro c hp
    change Layers.LowersAt q ν z Γ c (k+2) 1
    rw [← rate_top hd.pos]
    exact Layers.highest_at h hp hd hk le_rfl

theorem parameter_at : ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ slopeAt q ν z Γ = 2 * s^2 := by
  obtain ⟨hn, he⟩ := slope_bound_at h
  refine ⟨Real.sqrt (slopeAt q ν z Γ / 2), Real.sqrt_nonneg _, ?_, ?_⟩
  · exact (Real.sqrt_lt' zero_lt_one).mpr (by linarith only [he])
  rw [Real.sq_sqrt (div_nonneg hn zero_le_two)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Flow

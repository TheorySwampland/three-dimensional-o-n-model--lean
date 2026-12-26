module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers
import Mathlib.Analysis.Real.Sqrt

/-! At the origin the three charges are zero, one, and two. At the
opposite endpoint they are the top three charges, so reflection of
the lowering rates interchanges the roles of one and the slope. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow

open Collision
open Layers (slope_bound_at slope_highest_at slope_power)
open Descent (rate rate_penultimate rate_top)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {Δ : ℝ} {q : Cycle}

section

variable (h : SelectedAt ν S z μ Γ q)
include h

theorem origin_rates_at : RatesAt q ν z Γ (unitReading μ) false 0 (q.slopeAt ν z Γ) 0 where
  nonneg := (slope_bound_at h).1
  upper := (slope_bound_at h).2.le
  low hp := Layers.zero_at h hp
  mid hp := Layers.first_at h hp
  high hp := Layers.second_at h hp
  excess := Or.inl rfl

theorem tip_rates_at {k : ℕ} (hd : Terminal.Degree (unitReading μ) (k+2)) :
    RatesAt q ν z Γ (unitReading μ) true k (q.slopeAt ν z Γ) (rate (k+2) k) := by
  have hk : 2 ≤ k+2 := by omega
  have hm : rate (k+2) (k+1) = q.slopeAt ν z Γ :=
    (rate_penultimate hk).trans (slope_highest_at h hd hk).symm
  obtain ⟨hn, he⟩ := slope_bound_at h
  refine ⟨hn, he.le, ?_, ?_, ?_, Or.inr (hd.zero _ (by omega))⟩
  · exact fun hp => Layers.highest_at h hp hd hk (by omega)
  · intro c hp
    change Layers.LowersAt q ν z Γ c (k+1) (q.slopeAt ν z Γ)
    rw [← hm]
    exact Layers.highest_at h hp hd hk (by omega)
  · intro c hp
    change Layers.LowersAt q ν z Γ c (k+2) 1
    rw [← rate_top hd.pos]
    exact Layers.highest_at h hp hd hk le_rfl

theorem parameter_at : ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ q.slopeAt ν z Γ = 2 * s^2 := by
  obtain ⟨hn, he⟩ := slope_bound_at h
  refine ⟨Real.sqrt (q.slopeAt ν z Γ / 2), Real.sqrt_nonneg _, ?_, ?_⟩
  · exact (Real.sqrt_lt' zero_lt_one).mpr (by linarith only [he])
  rw [Real.sq_sqrt (div_nonneg hn zero_le_two)]
  ring

end

variable (h : Selected ν S z μ Δ q)
include h

theorem origin_rates : Rates q ν z Δ (unitReading μ) false 0 (q.slope ν z Δ) 0 := by
  simpa only [slope_power] using (origin_rates_at h.general).original

theorem tip_rates {k : ℕ} (hd : Terminal.Degree (unitReading μ) (k+2)) :
    Rates q ν z Δ (unitReading μ) true k (q.slope ν z Δ) (rate (k+2) k) := by
  simpa only [slope_power] using (tip_rates_at h.general hd).original

theorem parameter : ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ q.slope ν z Δ = 2 * s^2 := by
  simpa only [slope_power] using parameter_at h.general

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow

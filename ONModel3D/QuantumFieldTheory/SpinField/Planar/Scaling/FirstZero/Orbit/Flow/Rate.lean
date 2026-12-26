module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers
import Mathlib.Analysis.Real.Sqrt

/-! At the origin the three charges are zero, one, and two. At the
opposite endpoint they are the top three charges, so reflection of
the lowering rates interchanges the roles of one and the slope. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow

open Collision
open Layers (slope_bound slope_highest)
open Descent (rate rate_penultimate rate_top)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} {q : Cycle} (h : Selected ν S z μ Δ q)

include h

theorem origin_rates : Rates q ν z Δ (unitReading μ) false 0 (q.slope ν z Δ) 0 where
  nonneg := (slope_bound h).1
  upper := (slope_bound h).2.le
  low hp := Layers.zero h hp
  mid hp := Layers.first h hp
  high hp := Layers.second h hp
  excess := Or.inl rfl

theorem tip_rates {k : ℕ} (hd : Terminal.Degree (unitReading μ) (k+2)) :
    Rates q ν z Δ (unitReading μ) true k (q.slope ν z Δ) (rate (k+2) k) := by
  have hk : 2 ≤ k+2 := by omega
  have hm : rate (k+2) (k+1) = q.slope ν z Δ :=
    (rate_penultimate hk).trans (slope_highest h hd hk).symm
  obtain ⟨hn, he⟩ := slope_bound h
  refine ⟨hn, he.le, ?_, ?_, ?_, Or.inr (hd.zero _ (by omega))⟩
  · exact fun hp => Layers.highest h hp hd hk (by omega)
  · intro c hp
    change Layers.Lowers q ν z Δ c (k+1) (q.slope ν z Δ)
    rw [← hm]
    exact Layers.highest h hp hd hk (by omega)
  · intro c hp
    change Layers.Lowers q ν z Δ c (k+2) 1
    rw [← rate_top hd.pos]
    exact Layers.highest h hp hd hk le_rfl

theorem parameter : ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ q.slope ν z Δ = 2 * s^2 := by
  obtain ⟨hn, he⟩ := slope_bound h
  refine ⟨Real.sqrt (q.slope ν z Δ / 2), Real.sqrt_nonneg _, ?_, ?_⟩
  · exact (Real.sqrt_lt' zero_lt_one).mpr (by linarith only [he])
  rw [Real.sq_sqrt (div_nonneg hn zero_le_two)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow

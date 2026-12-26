module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Channel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
import Mathlib.Analysis.Real.Sqrt

/-! At the origin the three charges are zero, one, and two. At the
opposite endpoint they are the top three charges, so reflection of
the lowering rates interchanges the roles of one and the slope. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution

open Lower (slope slope_bound slope_highest)
open Descent (rate rate_penultimate rate_top)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
  {Δ : ℝ} {b : ℕ → ℝ} (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
  (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b)

include h hg hu hb

theorem origin_rates : Rates ν z Δ b false 0 (slope ν z Δ) 0 where
  nonneg := (slope_bound h hg hu hb).1
  upper := (slope_bound h hg hu hb).2.le
  low hp := Lower.zero h hg hu hp
  mid hp := Lower.first h hg hu hp
  high hp := Lower.second h hg hu hb hp
  excess := Or.inl rfl

theorem tip_rates {k : ℕ} (hd : Terminal.Degree b (k+2)) :
    Rates ν z Δ b true k (slope ν z Δ) (rate (k+2) k) := by
  have hk : 2 ≤ k+2 := by omega
  have hm : rate (k+2) (k+1) = slope ν z Δ :=
    (rate_penultimate hk).trans (slope_highest h hg hu hb hd hk).symm
  obtain ⟨hn, he⟩ := slope_bound h hg hu hb
  refine ⟨hn, he.le, ?_, ?_, ?_, Or.inr (hd.zero _ (by omega))⟩
  · exact fun hp => Lower.highest h hg hu hb hp hd hk (by omega)
  · intro c hp
    change Lower.Lowers ν z Δ c (k+1) (slope ν z Δ)
    rw [← hm]
    exact Lower.highest h hg hu hb hp hd hk (by omega)
  · intro c hp
    change Lower.Lowers ν z Δ c (k+2) 1
    rw [← rate_top hd.pos]
    exact Lower.highest h hg hu hb hp hd hk le_rfl

theorem parameter : ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ slope ν z Δ = 2 * s^2 := by
  obtain ⟨hn, he⟩ := slope_bound h hg hu hb
  refine ⟨Real.sqrt (slope ν z Δ / 2), Real.sqrt_nonneg _, ?_, ?_⟩
  · exact (Real.sqrt_lt' zero_lt_one).mpr (by linarith only [he])
  rw [Real.sq_sqrt (div_nonneg hn zero_le_two)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution

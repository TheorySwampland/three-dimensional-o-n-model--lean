module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Far.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Far.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Far.Source.Sum

/-! A finite distant column supplies an admissible source at every sufficiently large return. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg

open Collision Filter
open Cloud (Stage)
open FirstZero.Orbit.Leg (sum_close_of)
open FirstZero.Orbit (Cycle unitReading)
open Pole (sum total tip remote)
open List (replicate)

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {q : Cycle} {R ε : ℝ}

variable {Γ : Ring.Gauge}

theorem sum_close_at (h : SelectedAt ν S z μ Γ q) (k : ℕ) (hε : 0 < ε) :
    ∀ᶠ r in q.far, ∀ {p : Stage → Site}, Moving q.main p →
      |sum 0 (fun j => joinedAt q.main ν z Γ j r p) (fun j => pureAt q.main ν z Γ j r) k -
        total 0 (unitReading μ) k| ≤ ε :=
  sum_close_of 0 k (A := fun j => unitReading μ (j+1)) (B := unitReading μ)
    (fun j => joined_close_at h j) (tendsto_pure_at h) hε

theorem far_source_at (h : SelectedAt ν S z μ Γ q) (k : ℕ)
    (hR : |total 0 (unitReading μ) k| ≤ R) (hε : 0 < ε) :
    ∀ᶠ r in q.far, SourceAt q.main ν z Γ (1/4) R 1 ε (r/2) (k+4)
      (replicate k tip) (replicate (k+1) (remote r))
        (Pole.normalRatio Γ r k * total 0 (unitReading μ) k) := by
  filter_upwards [(eventually_ge_atTop (2:ℝ)).filter_mono q.far_le,
    sum_close_at h k (half_pos hε)] with r hr hs
  have hr' : 0 < r := by linarith only [hr]
  have hp := Γ.pos (half_pos hr')
  have he : |Pole.normalRatio Γ r k| ≤ 1 := by
    have hb : Γ.radial r ≤ Γ.rate (r/2) := (h.control.dom hr').trans
      (h.control.anti (half_pos hr') (half_le_self hr'.le))
    rw [Pole.normalRatio,abs_of_pos (pow_pos (div_pos (Γ.positive hr') hp) _)]
    exact pow_le_one₀ (div_nonneg (Γ.positive hr').le hp.le) ((div_le_one hp).mpr hb)
  refine source_of_trial_at q.main hr ?_ hε
    (fun hp => tendsto_trial_at q.main h.toSeparatedBound Γ k hr hp) ?_
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) he).trans hR
  intro p hmov
  rw [← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) he).trans (hs hmov)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg

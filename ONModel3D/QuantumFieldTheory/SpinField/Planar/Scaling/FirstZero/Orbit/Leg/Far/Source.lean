module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Far.Source.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Far.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Far.Trial

/-! A single reference value for the folded trials is available on
the outward return. The moving atom is controlled uniformly before
taking the sampled stage limit at each remote radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Collision Filter
open Cloud (Stage)
open Pole (sum total tip remote)
open List (replicate)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} {q : Cycle} {R ε : ℝ}

theorem sum_close (h : Selected ν S z μ Δ q) (k : ℕ) (hε : 0 < ε) :
    ∀ᶠ r in q.far, ∀ {p : Stage → Site}, Moving q.main p →
      |sum Δ (fun j => joined q.main ν z Δ j r p) (fun j => Leg.pure q.main ν z Δ j r) k -
        total Δ (unitReading μ) k| ≤ ε :=
  sum_close_of Δ k (A := fun j => unitReading μ (j+1)) (B := unitReading μ)
    (fun j => joined_close h j) (tendsto_pure h) hε

theorem far_source (h : Selected ν S z μ Δ q) (k : ℕ)
    (hR : |total Δ (unitReading μ) k| ≤ R) (hε : 0 < ε) :
    ∀ᶠ r in q.far, Source q.main ν z Δ (1/4) R 1 ε (r/2) (k+4)
      (replicate k tip) (replicate (k+1) (remote r)) (total Δ (unitReading μ) k) := by
  filter_upwards [(eventually_ge_atTop (2:ℝ)).filter_mono q.far_le,
    sum_close h k (half_pos hε)] with r hr hs
  exact source_of_trial q.main hr hR hε (fun hp => tendsto_trial q.main h.toRegular h.grid k hr hp) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

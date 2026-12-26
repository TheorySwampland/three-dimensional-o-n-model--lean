module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Far
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Joint

/-! A one-leg return bounds the whole remote column uniformly
on a fixed ball. No comparison at arbitrary large radii is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair

open Collision Filter QFTInfra.Foundation
open Pole (tip remote)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {q : Cycle}

theorem bounded_remote (h : SelectedAt ν S z μ Γ q) :
    ∀ᶠ R in q.far, RemoteBound Γ R := by
  filter_upwards [estimate_far_at h 1 ((1/2:ℝ) • tip) 2 zero_lt_one,
    (eventually_ge_atTop (10:ℝ)).filter_mono q.far_le] with R he hr x hx
  have hp := Γ.positive (by linarith only [hr] : 0 < R)
  have hn := Peak.ne_remote hr hx
  have hu := he [x] [remote R] rfl rfl (by simpa) (by simp [remote])
  have ht := hu.joint_le_on h.toSnapshot (by simp [List.Disjoint,hn]) (by positivity)
  rw [h.toSampleAt.joint_pair hn, pow_one, h.first, mul_one] at ht
  linarith only [hp,(abs_le.mp ht).2]

theorem bounded_power {Δ R : ℝ} (h : Regular ν z Δ) (hr : 10 ≤ R) :
    RemoteBound (Ring.homogeneous Δ) R :=
  fun {_} hx => Peak.remote_power h.lower h.upper hr hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair

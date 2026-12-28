module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Complete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pay the clipping error uniformly over the actual magnetic tags

The clipping order is fixed by the scale reserve. It does not depend
on the location, the length of the window, the failed level, or the
old observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse

open MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Budget.Trial

open Scale (step sigma)

def order (σ : ℝ) : ℕ := ⌈8 / σ⌉₊

theorem order_le {σ : ℝ} (h : 0 < σ) : 8 ≤ σ * (order σ + 1 : ℝ) := by
  rw [mul_comm,← div_le_iff₀ h]
  exact (Nat.le_ceil (8/σ)).trans (le_add_of_nonneg_right zero_le_one)

def allowance (C : ℝ) (k : ℕ) :=
  24 * ((32:ℝ)^(k+1) * (4 * (4 * Real.exp 1 * (k+1:ℝ))^(k+1) *
    (4096 * C)^(k+1)))

theorem allowance_nonneg {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    0 ≤ allowance C k := by unfold allowance; positivity

variable {ν : Channel.State} {R : ℕ} {N : ℝ}

theorem omega_power {α h : ℝ} (hn : 1 ≤ N) (k : ℕ)
    (hk : 8 ≤ sigma α h * (k+1:ℝ)) :
    (Scale.omega α h N ^ 2)^(k+1) ≤ 1 / N^4 := by
  have hp := zero_le_one.trans hn
  rw [Scale.omega, ← Real.rpow_mul_natCast hp, ← Real.rpow_mul_natCast hp,
    one_div,← Real.rpow_natCast,Nat.cast_ofNat, ← Real.rpow_neg hp]
  apply Real.rpow_le_rpow_of_exponent_le hn
  push_cast
  linarith only [hk]

theorem error_tag (t : Grid ν R N) (U : Finset Site)
    (ω : t.Ω U) (b : ↥(t.B U)) {i : ℕ} (hi : i < t.f)
    (k : ℕ) (hk : 8 ≤ t.σ * (k+1:ℝ)) :
    24 * error ν (t.tag U ω b i) k ≤ allowance t.C k / N^4 := by
  let o := Geometry.location t.r ω b
  let q := Scale.omega t.α (step t.J) N
  have ha := t.resolution.growth
  have hl : 1 ≤ t.length i := t.resolution.inner.trans (t.radii hi).1
  have hs := Relay.trial_square (o := o) ha hl (Relay.PairBound.full ha.free _) q
  have hc := ha.constant_pos
  have hm := even ha.free _ _ (by positivity : 0 ≤ 4096 * t.C * q^2) hs (k+1)
  have hw : (q^2)^(k+1) ≤ 1/N^4 := omega_power t.resolution.large.le k hk
  refine (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 24)).trans ?_
  rw [mul_pow (4096 * t.C), Nat.cast_add,Nat.cast_one]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hw
    (allowance_nonneg hc.le k)).trans_eq (by ring : allowance t.C k * (1/N^4) = _))
  unfold allowance
  exact le_of_eq (by ring)

theorem trial (t : Grid ν R N) (U : Finset Site)
    (ω : t.Ω U) (b : ↥(t.B U)) {i : ℕ} (hi : i < t.f) :
    24 * error ν (t.tag U ω b i) (order t.σ) ≤ allowance t.C (order t.σ) / N^4 :=
  error_tag t U ω b hi _ (order_le t.resolution.reserve)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse
end

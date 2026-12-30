module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Lower.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Orbit.Definition

/-! The primary maximum on a thermal row with a prescribed number of surrounding widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open scoped Topology

variable {β C B N D δ ε : ℝ} {μ : Collision.State} {a b x y z : Site}
    {R r T n J k : ℕ} {l : Observable → ℝ}

open Rigid.Local (Flip)
open Rigid.Local.Flip (act zero zero_act)
variable {ν : Collision.State} {L : ℕ}

structure Datum (ν : Collision.State) (n L J : ℕ) where
  a : Site
  b : Site
  R : ℕ
  N : ℝ
  positive : 0 < J
  starts : J ≤ n
  width : R ≤ L*n
  peak : Peak (coupling ν n) (state ν n) a b n J R N
  turn : Reflected (coupling ν n) (state ν n) a b n J R N
  far : a ∉ box (J*R) ∧ b ∉ box (J*R)
  mass : R * m (coupling ν n) ≤ (J:ℝ)⁻¹
  bond : ∀ z ∈ box (J*R), ∀ j : Fin 3,
    |response (state ν n) a b N (bondValue 2 (z,j))| ≤ (J:ℝ)⁻¹ * Unit.p ν n

namespace Datum

variable (d : Datum ν n L J)

include d in
theorem pos : 0 < n := d.positive.trans_le d.starts

theorem large : 0 < d.R := d.pos.trans_le d.peak.low

theorem reader (hr : r ≤ J*d.R) :
    Reader (coupling ν n) r (response (state ν n) d.a d.b d.N) :=
  scale_reader (d.peak.reader.resize hr) _

theorem within (hk : k ≤ J) : k*n ≤ J*d.R :=
  Nat.mul_le_mul hk d.peak.low

theorem turned (hk : 1 ≤ k) (hJ : k ≤ J) (g : Flip) :
    Strong (coupling ν n) 128
      (response (state ν n) (act g d.a) (act g d.b) d.N) (k*n) ((2*(k:ℝ))^(95/32:ℝ)) := by
  have hR : 0 < (d.R:ℝ) := Nat.cast_pos.mpr d.large
  have ht := d.turn g (k*n) (Nat.le_mul_of_pos_left _ hk) (d.within hJ)
  have he : ((k*n:ℕ):ℝ)/d.R ≤ k := (div_le_iff₀ hR).mpr (by
    exact_mod_cast Nat.mul_le_mul_left k d.peak.low)
  exact (scaled d.peak.positive ht).weaken (Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_left he zero_le_two) (by norm_num))

theorem power (hk : 1 ≤ k) (hJ : k ≤ J) :
    Strong (coupling ν n) 128 (response (state ν n) d.a d.b d.N) (k*n) ((2*(k:ℝ))^(95/32:ℝ)) := by
  simpa only [zero_act] using d.turned hk hJ zero

include d in
theorem mass_small : n * m (coupling ν n) ≤ (J:ℝ)⁻¹ :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr d.peak.low)
    (m_nonneg (Length.in_band d.peak.row.band))).trans d.mass

end Datum

structure Run (ν : Collision.State) where
  n : ℕ → ℕ
  L : ℕ → ℕ
  J : ℕ → ℕ
  late : Tendsto J atTop atTop
  d : ∀ i, Datum ν (n i) (L i) (J i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum
end

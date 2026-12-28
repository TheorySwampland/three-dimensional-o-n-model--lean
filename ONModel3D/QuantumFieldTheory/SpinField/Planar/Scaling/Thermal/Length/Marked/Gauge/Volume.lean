module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Lattice

/-! The denominator used in the row is the exact box sum at its
dyadic root. On a marked row its history controls the remnant
after finitely many halvings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked

open Critical Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Collision.Ring (spinUnit link reach cube cube_card_box cube_card_upper mem_box_reach_iff)
open Harmonic.Spatial (point unit unit_pos unit_zero)
open IntegerCharge.Growth.Price (Shape envelope)
open Reheat (profile)
open Return (rowUnit lattice_edge)
open scoped Topology

variable {α B r : ℝ} {b : ℕ → Band} {u : ℕ → ℕ} {P : FieldLaw 2}

def volume (β : Band) (n : ℕ) (r : ℝ) : ℝ :=
  unit n^3 * spinUnit (rowUnit β) n^2 * boxSum (XY.freeState β) (reach n r)

theorem calibrated (β : Band) (n : ℕ) :
    unit n^3 * spinUnit (rowUnit β) n^2 * boxSum (XY.freeState β) (2^n) = 1 := by
  have h := Return.rowUnit_eq β n
  rw [Collision.Fusion.A, Nat.cast_pow, Nat.cast_two,div_eq_mul_inv] at h
  rw [Return.spinUnit_eq,unit,inv_pow]
  exact Eq.trans (by ring) h

theorem remnant (hu : Tendsto u atTop atTop)
    (hα : 0 < α) (hB : 0 < B)
    (hh : ∀ᶠ i in atTop, Charge.Regular (X (b i)) (1+α) B (2^(u i)))
    (hr : 0 < r) (hr' : r ≤ 1) :
    ∀ᶠ i in atTop, volume (b i) (u i) r ≤ B*r := by
  filter_upwards [hh,(unit_zero hu).eventually_le_const hr] with i hi hi'
  let n := u i
  let t := reach n r
  have hz := unit_pos n
  have ht : 0 < t := Nat.floor_pos.mpr ((one_le_div hz).mpr hi')
  have hk : (t : ℝ) ≤ r * (↑(2^n : ℕ) : ℝ) := by
    rw [Nat.cast_pow,Nat.cast_two]
    exact (Nat.floor_le (div_nonneg hr.le hz.le)).trans_eq (by rw [unit,div_inv_eq_mul])
  have hle : t ≤ 2^n := Nat.cast_le.mp
    (hk.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hr'))
  have hv : (t : ℝ) / (↑(2^n : ℕ) : ℝ) ≤ r :=
    (div_le_iff₀ (by positivity)).mpr hk
  have he : ((t : ℝ) / (↑(2^n : ℕ) : ℝ))^(1+α) ≤ r :=
    (Real.rpow_le_rpow_of_exponent_ge (by positivity) (hv.trans hr')
      (le_add_of_nonneg_right hα.le)).trans ((Real.rpow_one _).le.trans hv)
  have hX : boxSum (XY.freeState (b i)) t ≤ B*r * boxSum (XY.freeState (b i)) (2^n) :=
    (hi t ht hle).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he hB.le) (positive (in_band (b i).property) _).le)
  refine (mul_le_mul_of_nonneg_left hX (mul_nonneg (pow_pos hz 3).le
    (sq_nonneg (spinUnit (rowUnit (b i)) n)))).trans_eq ?_
  rw [mul_left_comm,calibrated,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked
end

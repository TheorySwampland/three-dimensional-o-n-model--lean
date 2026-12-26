module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return.Pair
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spatial.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! At short distances the box sum obeys the magnetic record exponent.
At large distances sliding gives an exponent of two. In either case
the loss of three powers comes from converting mass to density. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price

open Filter Critical NonGaussian Threshold
open Harmonic.Spatial (unit unit_pos)
open Harmonic.Magnetic (mesh)
open Scaling.Collision.Ring (reach spinUnit)
open Scaling.FirstZero.Return (Tail)
open scoped Topology

variable {ν : History.State} {r d C K u : ℝ}

private theorem axial_at (hν : IsFreeBoundaryState betaChi ν) {v m : ℕ}
    (hv : 0 < v) (hm : 0 < m) (hK : 0 < K)
    (h₁ : boxSum ν v ≤ K * ((v:ℝ) / m)^d * boxSum ν m)
    (h₂ : u^2 * boxDensity ν m ≤ C) :
    ((v:ℝ) / m)^((3:ℝ)-d) * (u^2 * axial ν v) ≤ pointDecayConstant * K * C := by
  have hd := pointDecayConstant_pos
  have hu := (axial_upper hν hv).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ hd.le) (by positivity))
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (sq_nonneg u))
      (by positivity)
    _ = pointDecayConstant * K * (u^2 * boxDensity ν m) := by
      rw [Real.rpow_sub (by positivity), Real.rpow_ofNat, boxDensity]
      have hp : 0 < ((v:ℝ) / m)^d := by positivity
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (mul_pos hd hK).le

private theorem pass (A : Sample.Family ν) (U : Tail) (hr : 0 < r) (hK : 0 < K)
    (hb : ∀ n : ℕ, spinUnit A.z n ^ 2 * boxDensity ν (2^n) ≤ C)
    (hx : ∀ᶠ n in (U.val : Filter ℕ), 0 < reach n r →
      boxSum ν (reach n r) ≤ K * ((reach n r : ℝ) / (↑(2^n:ℕ):ℝ))^d * boxSum ν (2^n)) :
    r^((3:ℝ)-d) * profile A U r ≤ pointDecayConstant * K * C := by
  have ht : Tendsto (fun n => (reach n r : ℝ) / (↑(2^n:ℕ):ℝ))
      (U.val : Filter ℕ) (𝓝 r) := by
    simpa only [reach,unit,div_inv_eq_mul,Nat.cast_pow,Nat.cast_two,
      id_eq,Int.cast_neg,Int.cast_natCast,neg_div,neg_neg] using
      (Harmonic.Spatial.floor_limit (tendsto_id.mono_left U.property) hr).neg
  refine le_of_tendsto ((ht.rpow_const (.inl hr.ne')).mul (axial_limit A U hr)) ?_
  filter_upwards [hx,ht.eventually_const_lt hr] with n hn hp
  rw [lt_div_iff₀ (by positivity), zero_mul] at hp
  have hv : 0 < reach n r := Nat.cast_pos.mp hp
  exact axial_at A.calibrate.free hv (by positivity) hK (hn hv) (hb n)

private theorem calibration (A : Sample.Family ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, spinUnit A.z n ^ 2 * boxDensity ν (2^n) ≤ C := by
  obtain ⟨C,hC,hb⟩ := A.calibrate.bound
  refine ⟨C,zero_lt_one.trans_le hC,fun n => ?_⟩
  simpa only [spinUnit, Harmonic.Magnetic.radius] using (hb (mesh n)).2

theorem local_bound (A : Sample.Family ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : Tail}, A.E ∈ U.val → ∀ {r : ℝ}, 0 < r → r ≤ 1 →
      r^(2-A.η) * profile A U r ≤ C := by
  obtain ⟨C,hC,hb⟩ := calibration A
  have hd := pointDecayConstant_pos
  have hp : 0 < 1 + A.η := add_pos zero_lt_one A.records.positive
  refine ⟨pointDecayConstant * (2:ℝ)^(0+(1+A.η)) * C, by positivity, ?_⟩
  intro U he r hr hr'
  rw [show 2 - A.η = 3 - (1+A.η) by ring]
  refine pass A U hr (by positivity) hb ?_
  have hE : ∀ᶠ n in (U.val : Filter ℕ), n ∈ A.E := he
  filter_upwards [hE] with n hn hv
  have hle : reach n r ≤ 2^n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    refine (Nat.floor_le (div_nonneg hr.le (unit_pos n).le)).trans ?_
    rw [unit, div_inv_eq_mul, Nat.cast_pow, Nat.cast_two]
    exact mul_le_of_le_one_left (by positivity) hr'
  exact Return.mass_bound A.calibrate.free hp.le le_rfl (A.records.selected n hn) _ hv hle

theorem distant_bound (A : Sample.Family ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Tail) {r : ℝ}, 1 ≤ r → r * profile A U r ≤ C := by
  obtain ⟨C,hC,hb⟩ := calibration A
  refine ⟨pointDecayConstant * slidingConstant * C,
    mul_pos (mul_pos pointDecayConstant_pos slidingConstant_pos) hC, ?_⟩
  intro U r hr
  have hx (n : ℕ) : (2:ℕ)^n ≤ reach n r := by
    refine Nat.le_floor ?_
    rw [unit, div_inv_eq_mul, Nat.cast_pow, Nat.cast_two]
    exact le_mul_of_one_le_left (by positivity) hr
  have ht := pass A U (zero_lt_one.trans_le hr) (d := 2) slidingConstant_pos hb
    (Eventually.of_forall fun n _ => by
      have he := boxSum_scale A.calibrate.free (by positivity) (hx n)
      rw [Real.rpow_ofNat]
      exact ((div_le_iff₀ (by positivity : 0 < (reach n r : ℝ)^2)).mp he).trans_eq
        (by rw [div_pow]; ring))
  simpa only [show (3:ℝ)-2 = 1 by norm_num, Real.rpow_one] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price

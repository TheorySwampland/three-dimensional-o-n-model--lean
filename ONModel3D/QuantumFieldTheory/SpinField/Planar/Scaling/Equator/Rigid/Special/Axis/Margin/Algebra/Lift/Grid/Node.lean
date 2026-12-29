module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Displacement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Step
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Exact lattice sites for simultaneous positive heat time and a transverse spatial displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null

open Critical Filter
open Equator.Plane (place)
open Equator.Loop.Time.Light.Energy (ticks)
open Equator.Loop.Time.Light.Plane (count)
open Recovery.Plane.Cone
open Stress.Fixed.Construction.Mesh.Rotation.Spectrum (across)
open scoped Topology
open UniqueCFT.Entropy

/-- The number of single time steps is twice the heat clock's tick count. -/
def node (t : ℕ → ℝ) (s a : ℝ) (n : ℕ) : Site :=
  ![((2 * count t s n : ℕ) : ℤ), Position.offset t ((a : ℂ) * Complex.I) n 0,
    Position.offset t ((a : ℂ) * Complex.I) n 1]

@[simp] theorem node_time (t : ℕ → ℝ) (s a : ℝ) (n : ℕ) :
    node t s a n 0 = ((2 * count t s n : ℕ) : ℤ) := rfl

theorem node_time_nonneg (t : ℕ → ℝ) (s a : ℝ) (n : ℕ) :
    0 ≤ node t s a n 0 := by rw [node_time]; exact Int.natCast_nonneg _

theorem node_across (t : ℕ → ℝ) (s a : ℝ) (n : ℕ) :
    across 0 (node t s a n) = place (Position.offset t ((a : ℂ) * Complex.I) n) := by
  funext i
  fin_cases i <;> simp [across, node, place]

variable {U : Ultrafilter ℕ} {t : ℕ → ℝ} {s : ℝ}

theorem node_time_tendsto (ht : Tendsto t U atTop) (hs : 0 < s) (a : ℝ) :
    Tendsto (fun n => node t s a n 0) U atTop := by
  have h := tendsto_natCast_atTop_atTop (R := ℤ) |>.comp (Ray.count_limit ht hs)
  apply tendsto_atTop_mono (fun n => ?_) h
  change (count t s n : ℤ) ≤ node t s a n 0
  rw [node_time, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [Int.natCast_nonneg (count t s n)]

theorem node_rescale (ht : Tendsto t U atTop) (hs : 0 < s) (a : ℝ) (i : Fin 3) :
    Tendsto (fun n => (node t s a n i : ℝ) / Real.exp (t n)) U (𝓝 (![s,0,a] i)) := by
  have htime : Tendsto (fun n => (count t s n : ℝ) / Real.exp (t n)) U (𝓝 (s / 2)) := by
    have h := (tendsto_nat_floor_mul_div_atTop (show 0 ≤ s / 2 from div_nonneg hs.le zero_le_two)).comp
      (Real.tendsto_exp_atTop.comp ht)
    refine h.congr fun n => ?_
    dsimp only [Function.comp_apply, count, ticks]
    rw [show s / 2 * Real.exp (t n) = Real.exp (t n) / 2 * s by ring]
  have hcast (n : ℕ) (j : Fin 2) :
      (Position.offset t ((a : ℂ) * Complex.I) n j : ℝ) =
        2 * (Position.halfSteps t ((a : ℂ) * Complex.I) n j : ℝ) := by
    change ((2 • Position.halfSteps t ((a : ℂ) * Complex.I) n j : ℤ) : ℝ) = _
    norm_num [nsmul_eq_mul]
  fin_cases i
  · change Tendsto (fun n => (node t s a n 0 : ℝ) / Real.exp (t n)) U (𝓝 s)
    have h := htime.const_mul 2
    simpa only [node_time, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Nat.cast_mul,
      Nat.cast_ofNat, ← mul_div_assoc, show 2 * (s / 2) = s by ring] using h
  · change Tendsto (fun n => (Position.offset t ((a : ℂ) * Complex.I) n 0 : ℝ) / Real.exp (t n))
      U (𝓝 0)
    simpa only [hcast, ite_true, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero] using
      Position.halfSteps_limit ht ((a : ℂ) * Complex.I) 0
  · change Tendsto (fun n => (Position.offset t ((a : ℂ) * Complex.I) n 1 : ℝ) / Real.exp (t n))
      U (𝓝 a)
    simpa only [hcast, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
      zero_mul, add_zero, zero_add] using Position.halfSteps_limit ht ((a : ℂ) * Complex.I) 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal.Box
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Replacement.Local
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform quadratic control in the very free volume used by the prediction.
Signs are retained in the signal and removed only for the variance bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root.Pulse.Far
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {p : RealTest}
    {u v : ℕ → ℕ} {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i} {Q : FieldLaw 2}
    {a ε T : ℝ} {g : SpinTest 2} {n : ℕ}

theorem variance_cost (hν : IsFreeBoundaryState betaChi ν) {z D B : ℝ} (ha : 0 < a)
    (hn : 0 < n) (hn' : 1 ≤ a * (n:ℝ)) (hz : 0 < z) (hB : 0 ≤ B)
    (hw : z * unit ν ⌊2*a*(n:ℝ)⌋₊ ≤ D) (w : Site → ℝ)
    (hb : ∀ x, |w x| ≤ ((n:ℝ)⁻¹)^3 * z * B) :
    Signal.variance ν (box ⌊a*(n:ℝ)⌋₊) w ≤ 27 * a^3 * D^2 * (2*a)^3 * B^2 := by
  let r := ⌊a * (n:ℝ)⌋₊
  let R := ⌊2*a * (n:ℝ)⌋₊
  have hf : 2*r ≤ R := by
    apply Nat.le_floor
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) zero_le_two
  have hr : 0 < r := Nat.floor_pos.mpr hn'
  have hR : (0:ℝ) < R := Nat.cast_pos.mpr (by omega)
  have hq : (R:ℝ) ≤ 2*a*n := Nat.floor_le (by positivity)
  have hsub (x : Site) (hx : x ∈ box r) : x - 0 ∈ box r := by simpa only [sub_zero] using hx
  have hi := Signal.variance_le_card (s := box r) (w := w) hν
    (Signal.translated_sub_mem hsub) (by positivity) (fun x _ => hb x)
  have hcard := Signal.translated_card_le (s := box r) (x₀ := 0) hn' hsub
  have hp := Threshold.boxSum_pos hν (2*r)
  have hm := Threshold.boxSum_mono hν hf
  refine hi.trans ((mul_le_mul hcard (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
    (by positivity) (by positivity)).trans ?_)
  have he : z^2 * boxSum ν R ≤ D^2 * (2*a*n)^3 := by
    have hu := pow_le_pow_left₀ (mul_nonneg hz.le (unit_nonneg ν R)) hw 2
    rw [mul_pow,unit,Real.sq_sqrt (Threshold.boxDensity_pos hν
      (Nat.cast_pos.mp hR)).le,Threshold.boxDensity,← mul_div_assoc,div_le_iff₀ (by positivity)] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hq _) (sq_nonneg D))
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  convert mul_le_mul_of_nonneg_left he (show 0 ≤ 27 * a^3 * B^2 / (n:ℝ)^3 by positivity) using 1 <;>
    field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Single.Dyadic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Pair
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Calibrate the lattice charge by the actual per-component magnetic unit. No new spectrum is selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Single

open Critical Collision Filter MeasureTheory QFTInfra.Foundation NonGaussian
open Collision.Ring (Gauge BoxBound factor factor_pos spinUnit link reach mem_box_reach_iff)
open Harmonic.Magnetic (mesh vanishing)
open Harmonic.Spatial (point unit unit_pos unit_zero)
open Thermal.Bond (price)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Selection.Letter.Packet.Field.Radial (System)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {Δ r ε : ℝ} {u : ℕ → ℕ} {a : ℕ → Spacing} {x y : Point 2}
variable (d : System Q Δ)


def chargeUnit : Spacing := ⟨gain Q / Real.sqrt 2,div_pos d.positive (by positivity)⟩

theorem charge_pair (hxy : x ≠ y) :
    (chargeUnit d).val ^ 2 * (2 * Equator.Magnetic.kernel Q 2 ![0,0] ![x,y]) =
      powerKernel Δ x y := by
  have he : gain Q ^ 2 * Equator.Magnetic.kernel Q 2 ![0,0] ![x,y] =
      powerKernel Δ x y := by
    have h := d.geometry.pair 0 0 x y hxy
    rw [ite_eq_left rfl] at h
    exact h
  rw [← he,chargeUnit]
  simp only [div_pow,Real.sq_sqrt zero_le_two]
  ring

theorem charge_grid (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (a i)) atTop (𝓝 Q))
    (hxy : x ≠ y) :
    Tendsto (fun i => grid ν (adjust (chargeUnit d) (probeUnit ν S f)) (a i) x y)
      atTop (𝓝 (powerKernel Δ x y)) := by
  rw [← charge_pair d hxy]
  refine ((Equator.Magnetic.grid_limit hν hS hf ha hl hxy).const_mul
    ((chargeUnit d).val ^ 2)).congr fun i => ?_
  simp only [grid, adjust, mul_pow, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Single
end

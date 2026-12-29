module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear
import Mathlib.Tactic.Linarith

/-! On the same reporting shell the normalized origin is bounded and
the displacement error is linear in the ratio of the two lattice radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin

open Critical Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root.Pulse.Far

variable {ν : Bond.State} {S : LatticeFamily} {p : RealTest} {a : ℝ}
    {n r l : ℕ} {A : ℝ}

theorem central (h : Envelope ν A) (hr : 1 ≤ r) (c : Fin 2) :
    prediction (field 0 c) r ≤ A * unit ν r := by
  have hb : IsBoundedObservable (field 0 c) := coordinate_bounded 0 c
  rw [prediction_wall hb.1]
  have hi := (hb.gibbsAverage (box (r-1))).integrable (freeCube r)
  simpa only [integral_const, probReal_univ, one_smul] using integral_mono hi.abs
    (integrable_const _) (h r 0 hr (by omega) 0 (Displacement.origin_mem 0) c)

theorem bounded_spin (ν : Bond.State) (S : LatticeFamily) (p : RealTest) (hn : 0 < n) (c : Fin 2) :
    IsBoundedObservable (spin ν S p n hn c) :=
  (coordinate_bounded 0 c).smul (probeUnit ν S p (reciprocal n hn)).val

theorem prices (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ht : Current.BoundedTwist) (ha : 0 < a) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ hn : 0 < n, ∀ c : Fin 2,
      prediction (spin ν S p n hn c) ⌊a*(n:ℝ)⌋₊ ≤ C ∧
      ∀ l : ℕ, 1 ≤ l → 32*l ≤ ⌊a*(n:ℝ)⌋₊ → ∀ x ∈ box l,
        prediction (spin ν S p n hn c -
          (probeUnit ν S p (reciprocal n hn)).val • field x c) ⌊a*(n:ℝ)⌋₊ ≤
          C * ((l:ℝ) / ⌊a*(n:ℝ)⌋₊) := by
  obtain ⟨A,hA,h⟩ := envelope hν ht
  obtain ⟨B,hB,hb⟩ := shell hν ht hA h
  obtain ⟨D,hD,hd⟩ := shell_bound hν hS hp ha
  let C := max A B * D
  have hu := hA.trans_le (le_max_left A B)
  refine ⟨C, mul_pos hu hD, ?_⟩
  filter_upwards [hd, (floor_large tendsto_id ha).eventually_ge_atTop 1] with n hw hr hn c
  let z := (probeUnit ν S p (reciprocal n hn)).val
  have hz : 0 < z := (probeUnit ν S p _).property
  let r := ⌊a*(n:ℝ)⌋₊
  constructor
  · change prediction (z • field 0 c) r ≤ C
    rw [prediction_smul, abs_of_pos hz]
    refine (mul_le_mul_of_nonneg_left (central h hr c) hz.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul (le_max_left ..) (hw hn) (mul_nonneg hz.le (unit_nonneg _ _)) hu.le
  intro l hl hrl x hx
  change prediction (z • field 0 c - z • field x c) r ≤ C * _
  rw [← smul_sub, prediction_smul, abs_of_pos hz]
  refine (mul_le_mul_of_nonneg_left (hb r l hl hrl x hx c) hz.le).trans ?_
  rw [← mul_assoc, mul_left_comm z]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (le_max_right ..) (hw hn) (mul_nonneg hz.le (unit_nonneg _ _)) hu.le)
    (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin

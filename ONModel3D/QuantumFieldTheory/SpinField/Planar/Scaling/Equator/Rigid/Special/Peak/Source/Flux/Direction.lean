module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Cube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The three quadratic velocity fields in absolute coordinates
and the corrected tensor on the actual lattice. Their contraction
against the moving cutoff is a local vector reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Entries)
open Selection.Speed (spacing)
open Selection.Observation.Estimate.Discrete (Raw tensor)
open WallFilter (Polar Scalar Reading)
open scoped Topology

open Equator.Quiet.Profile.Insertion (cut)
open QFTInfra.Foundation (Point radius)
open Mesh.Grid.Cube (sites)

def speed (F : Frame) (k j : Fin 3) (z : Site) :=
  2 * F.position z k * F.position z j -
    if k = j then ∑ i, F.position z i ^ 2 else 0

def field (F : Frame) (U : Raw) (u : ℝ) (k : Fin 3) :=
  Count.traction (spacing F.t) (F.extent u) (F.clip u) (speed F k)
    (Count.corrected (spacing F.t) U F.A)

def marked (F : Frame) (U : Raw) (u : ℝ) (Z : Observable) (k : Fin 3) :=
  field F U u k * Z

theorem speed_bound (F : Frame) {u : ℝ} (hu : 0 < u) {z : Site}
    (hz : ‖z‖ ≤ 33 * (u * exp F.t)) (k j : Fin 3) :
    |speed F k j z| ≤ (5445 * u) * u := by
  have hp : ‖F.position z‖ ≤ 33 * u := by
    rw [Frame.position_norm, div_le_iff₀ (exp_pos _), mul_assoc]
    exact hz
  have h (i : Fin 3) : |F.position z i| ≤ 33 * u :=
    (show |F.position z i| ≤ ‖F.position z‖ by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (F.position z) i).trans hp
  have h₁ : |2 * F.position z k * F.position z j| ≤ 2 * (33 * u)^2 := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos, mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (h k) (h j) (abs_nonneg _) (by positivity))
      zero_le_two
  have h₂ : |if k = j then ∑ i, F.position z i ^ 2 else (0 : ℝ)| ≤ 3 * (33 * u)^2 := by
    split
    · refine (Finset.abs_sum_le_sum_abs ..).trans ?_
      have hh (i : Fin 3) : |F.position z i ^ 2| ≤ (33 * u)^2 := by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
      simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i)
    rw [abs_zero]
    positivity
  exact ((abs_sub ..).trans (add_le_add h₁ h₂)).trans_eq (by ring)

variable (F : Frame) (p : Equiv.Perm (Fin 3)) (a : Fin 3 → Bool)

theorem position_cubic (z : Site) (i : Fin 3) :
    F.position (sites p a z) i = (Stress.direction (a i) : ℝ) * F.position z (p i) := by
  change ((Stress.direction (a i) * z (p i) : ℤ) : ℝ) / exp F.t = _
  rw [Int.cast_mul, mul_div_assoc]
  rfl

theorem square_cubic (z : Site) :
    ∑ i, F.position (sites p a z) i ^ 2 = ∑ i, F.position z i ^ 2 := by
  refine Fintype.sum_equiv p _ _ fun i => ?_
  rw [position_cubic]
  cases a i <;> simp [Stress.direction]

theorem clip_cubic (u : ℝ) (z : Site) : F.clip u (sites p a z) = F.clip u z := by
  simp only [Frame.clip, Equator.Quiet.Profile.Insertion.cut, radius, square_cubic]

theorem speed_cubic (k j : Fin 3) (z : Site) :
    speed F (p k) (p j) z = (Stress.direction (a k) : ℝ) * (Stress.direction (a j) : ℝ) *
      speed F k j (sites p a z) := by
  unfold speed
  rw [square_cubic]
  simp only [position_cubic, p.injective.eq_iff]
  by_cases h : k = j
  · subst j
    cases a k <;> norm_num [Stress.direction]
  cases a k <;> cases a j <;> norm_num [h, Stress.direction]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Flux.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Cell.Multiplier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Axis.Region
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Weights for summation by parts. Both coordinates of a
central increment are measured at the same real physical mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh
open Selection.Observation.Estimate.Discrete (Raw vector tensor diff)
open Selection.Observation.Estimate.Discrete.Common
open Displacement (step)
open Response (mesh mesh_val)
open Selection.Speed (spacing)
open QFTInfra.LatticeMaximalCorrelation (shift)
open OrderedPhase.Wick (axisDerivative)
open Insertion (Frame)
open Rigid.Special.WallFilter
open Real (exp)

variable {F : Frame} {n : ℕ} {i : Fin 3} {u K : ℝ} {U : Raw}

structure Aligned (F : Frame) (u : ℝ) (n : ℕ) : Prop where
  pos : 0 < u
  large : 128 ≤ u*exp F.t
  lower : (n:ℝ) ≤ u*exp F.t
  upper : u*exp F.t ≤ n+1

theorem Aligned.index (h : Aligned F u n) : 0 < n := by
  exact Nat.cast_pos (α := ℝ) |>.mp (by linarith only [h.large,h.upper])

theorem Aligned.length (h : Aligned F u n) :
    u/2 ≤ ratio (spacing F.t) n ∧ ratio (spacing F.t) n ≤ u := by
  have he := ratio_exp h.index F.t
  constructor
  · apply le_of_mul_le_mul_right _ (Real.exp_pos F.t)
    linarith only [he,h.large,h.upper]
  apply le_of_mul_le_mul_right _ (Real.exp_pos F.t)
  linarith only [he,h.lower]

def volumeWeight (F : Frame) := ((exp F.t)^3)⁻¹

def sampleValue (s : Stream i) (n : ℕ) (j : Fin 3) (a : Site) :=
  Stokes.velocity s.P j (Stress.position (mesh n) a)

def volumeValue (F : Frame) (s : Stream i) (n : ℕ) (j : Fin 3) (a : Site) :=
  volumeWeight F * sampleValue s n j a

def smoothValue (F : Frame) (s : Stream i) (n : ℕ) (l j : Fin 3) (a : Site) :=
  volumeWeight F * ((ratio (spacing F.t) n)⁻¹ *
    axisDerivative l (Stokes.velocity s.P j) (Stress.position (mesh n) a))

def change (F : Frame) (u : ℝ) (s : Stream i) (n : ℕ) (j : Fin 3) (a : Site) :=
  volumeValue F s n j a - F.clip u a * (Pi.single i 1 : Point 2) j

def discrepancy (F : Frame) (s : Stream i) (n : ℕ) (l j : Fin 3) (a : Site) :=
  smoothValue F s n l j a - diff (spacing F.t) l (volumeValue F s n j) a

theorem change_le (h : Aligned F u n) {s : Stream i} (hs : s.Control K)
    (j : Fin 3) (a : Site) :
    |change F u s n j a| ≤ (K+1) * volumeWeight F := by
  have hp : 0 ≤ volumeWeight F := by unfold volumeWeight; positivity
  have hv : |volumeValue F s n j a| ≤ volumeWeight F * K := by
    rw [volumeValue,abs_mul,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (hs j _).1 hp
  have hc := (F.clip_cut h.pos).bound a
  have hc' : |F.clip u a * (Pi.single i 1 : Point 2) j| ≤ volumeWeight F := by
    rw [abs_mul,abs_of_nonneg hc.1]
    refine (mul_le_of_le_one_right hc.1 ?_).trans hc.2
    rw [Pi.single_apply]
    split <;> norm_num
  exact (abs_sub ..).trans ((add_le_add hv hc').trans_eq (by ring))

theorem diff_eq (F : Frame) (s : Stream i) (n : ℕ) (l j : Fin 3) (a : Site) :
    diff (spacing F.t) l (volumeValue F s n j) a =
      volumeWeight F * ((ratio (spacing F.t) n)⁻¹ * diff (mesh n) l (sampleValue s n j) a) := by
  have h₁ : 0 < (spacing F.t).val := (spacing F.t).property
  have h₂ : 0 < (mesh n).val := (mesh n).property
  unfold diff volumeValue ratio
  field_simp

theorem discrepancy_le (h : Aligned F u n) {s : Stream i} (hs : s.Control K)
    (l j : Fin 3) (a : Site) :
    |discrepancy F s n l j a| ≤
      ((ratio (spacing F.t) n)⁻¹ * (K*(n:ℝ)⁻¹)) * volumeWeight F := by
  have hv : 0 ≤ volumeWeight F := by unfold volumeWeight; positivity
  have hr := ratio_pos (spacing F.t) n
  rw [discrepancy,diff_eq,smoothValue,← mul_sub,← mul_sub,abs_mul,abs_of_nonneg hv,
    abs_mul,abs_of_pos (inv_pos.mpr hr),abs_sub_comm,mul_comm _ (volumeWeight F)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (first_bound h.index (Stokes.velocity s.P j) (fun x => (hs j x).2) l a)
      (inv_pos.mpr hr).le) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end

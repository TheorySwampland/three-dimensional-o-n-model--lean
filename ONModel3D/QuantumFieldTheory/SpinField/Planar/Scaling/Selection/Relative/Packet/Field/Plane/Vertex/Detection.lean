module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Budget
import Mathlib.Tactic.Linarith

/-! The surface estimate excludes a silent direction. For fixed
height and normal cutoff take one sufficiently large area, then
send the cutoff to infinity before the height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical MeasureTheory Filter Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point Config)
open Stress.Shear.Net.Window (Atom placed reflected radial)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)

open QFTInfra.Foundation (radius)
open Stress.Insertion.Radial (Lowest Eigen)
open Annulus.Symmetry (fixedEigen mem_eigen)
open Reference Meet.Reading
open LocalTest (regular)
open Low (Observation Setup)
open Meet.Restart.Layer (slice_summable slice_hasSum)
local notation "G" => magneticExtension (normalizedKernel Q)
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ} {v : Model Q Δ m A} (h : Joint Q) {z : space Q Δ}

open Stress.Fixed.Construction.Mesh.Root (embed)
open Annulus.Symmetry.Physical.Translation (shift)
open Annulus (move move_preserving move_add)
open Recovery.Strong.Magnetic (info)

open NonGaussian (betaChi)
variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

private theorem compare {A B C D E F : ℝ}
    (h : A-B = 2*(C-D)) (ha : |A| ≤ E) (hb : |B| ≤ F) :
    C ≤ |D| + F + E := by
  linarith only [h,(abs_le.mp ha).2,(abs_le.mp hb).1,
    le_abs_self D,(abs_nonneg _).trans ha,(abs_nonneg _).trans hb]

theorem detected_of_saving {r : ℕ} (b : Setup v r) (u : Fin r → ℝ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (he : Low.Outer v)
    (hE : Saving h v (b.state u) (b.potential u)) (hu : b.Silent u) : u = 0 := by
  by_contra hn
  have hz := mem_eigen.mp (b.state_mode u).1
  have hl := lowest b u
  obtain ⟨K,hK,hk⟩ := below_signal h b u hn
  obtain ⟨A,hA,ha⟩ := small_bulk v b u hν hS hp hQ he hu
  obtain ⟨B,hB,hb⟩ := face_budget v.system h hz hl
  obtain ⟨D,hD,hd⟩ := opposite_budget h v hz hl (b.symmetric u)
  obtain ⟨η,hη,E,hE,he⟩ := error_budget h v hE
  let C := A+B+D+E
  have hC : 0 ≤ C := by unfold C; positivity
  refine Plane.contradict hK hC hη ?_
  filter_upwards [hk,he,eventually_ge_atTop 2] with t h₁ h₂ ht
  intro L hL
  have ht₁ : 1 ≤ t := by omega
  obtain ⟨M,hM,hb₁,hM',ho⟩ := ((h₁ L hL).and ((ha L (by omega)).and
    ((h₂ L).and (hd t ht₁ L)))).exists
  have ht₀ : 0 < (t:ℝ) := Nat.cast_pos.mpr ht₁
  have hA' : A ≤ C := by unfold C; linarith only [hB,hD,hE]
  have hB' : B ≤ C := by unfold C; linarith only [hA,hD,hE]
  have hD' : D ≤ C := by unfold C; linarith only [hA,hB,hE]
  have hE' : E ≤ C := by unfold C; linarith only [hA,hB,hD]
  have hr : |⟪forecast Q (lift v (bulk v (b.potential u) L M).val),
      row M (face v.system h (b.state u) t)⟫| ≤ C * Real.sqrt (C/(L:ℝ)) := by
    rw [← Real.norm_eq_abs,mul_comm]
    refine (norm_inner_le_norm ..).trans (mul_le_mul ?_ ((hb t M).trans hB')
      (norm_nonneg _) (Real.sqrt_nonneg _))
    refine (forecast_norm _).trans ((lift_norm v _).trans (Real.le_sqrt_of_sq_le ?_))
    exact hb₁.trans (div_le_div_of_nonneg_right hA' (Nat.cast_nonneg L))
  refine hM.trans ((compare (balance v hν hS hp hQ (b.symmetric u)
    (face_upper v.system h (b.state u) ht) L M) hr hM').trans ?_)
  exact add_le_add_left (add_le_add
    (ho.trans (div_le_div_of_nonneg_right hD' (by positivity)))
    (mul_le_mul_of_nonneg_right hE' (Real.rpow_nonneg ht₀.le _))) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end

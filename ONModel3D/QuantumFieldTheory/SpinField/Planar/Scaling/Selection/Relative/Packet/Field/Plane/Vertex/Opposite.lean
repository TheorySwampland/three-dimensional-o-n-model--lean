module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Loss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The discarded layer on the reflected side has a uniform
sixth-order bound. Its normal sum spends one additional power
of the layer index, independently of the cutoff. -/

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

variable (v : Model Q Δ m A)
open Finset

def charge (z : space Q Δ) := (8:ℝ)^6 * (6^6 * ‖z‖)

theorem charge_nonneg (z : space Q Δ) : 0 ≤ charge z := by unfold charge; positivity

theorem translated_cost (hz : Eigen G Δ 3 z) (hl : Lowest z)
    (F : regular v.fixed) {t : ℕ} (ht : 1 ≤ t) {j : ℤ} (hj : j ≤ 0)
    (n : ℕ) (y : Tangent) :
    |radius (spot t 0 y)^6 * ⟪lift v (atSite v (piece F n) j y).val,face v.system h z t 0⟫| ≤
      charge z * (Orbit.weight 6 n * ‖(piece F n).val‖) := by
  rw [point_pair h v,sub_zero]
  have hr : radius (spot t 0 y) ≤ 8 * radius (spot t j y) := by
    have he := upper_distance ht (le_refl (0:ℤ)) y
    rw [norm_zero,add_zero] at he
    linarith only [he,lower_distance t hj y,norm_nonneg j]
  have hc := local_cost h v hz hl (piece_local F n) (spot t j y)
  have h₁ : 0 ≤ radius (spot t 0 y) := Real.sqrt_nonneg _
  have h₂ : 0 ≤ radius (spot t j y) := Real.sqrt_nonneg _
  rw [abs_mul,abs_of_nonneg (pow_nonneg h₁ 6)]
  rw [abs_mul,abs_of_nonneg (pow_nonneg h₂ 6)] at hc
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₁ hr 6) (abs_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc,charge,mul_assoc]
  exact mul_le_mul_of_nonneg_left hc (by norm_num)

theorem reflected_cost (hz : Eigen G Δ 3 z) (hl : Lowest z)
    (F : regular v.fixed) {t : ℕ} (ht : 1 ≤ t) (L n : ℕ) (y : Tangent) :
    |radius (spot t 0 y)^6 * ⟪lift v (reflectedLayer v F L n y).val,face v.system h z t 0⟫| ≤
      charge z * (Orbit.weight 7 n * ‖(piece F n).val‖) := by
  let c := charge z * (Orbit.weight 6 n * ‖(piece F n).val‖)
  have hc : 0 ≤ c := mul_nonneg (charge_nonneg z)
    (mul_nonneg (zero_le_one.trans (Orbit.weight_one ..)) (norm_nonneg _))
  simp only [reflectedLayer,Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul,
    sum_inner,real_inner_smul_left,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have he (j : ℤ) (hj : j ∈ positive L) : 1-j ≤ 0 :=
    sub_nonpos.mpr (positive_mem.mp hj).2
  refine (sum_le_sum (g := fun j => weight L j * c) ?_).trans ?_
  · intro j hj
    rw [mul_left_comm,abs_mul,abs_of_nonneg (weight_nonneg L j)]
    exact mul_le_mul_of_nonneg_left
      (translated_cost h v hz hl F ht (he j (mem_filter.mp hj).1) n y) (weight_nonneg _ _)
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right
    ((weight_sum_le L n).trans (le_add_of_nonneg_right zero_le_one)) hc).trans_eq ?_
  unfold c Orbit.weight
  ring

theorem opposite_cost (hz : Eigen G Δ 3 z) (hl : Lowest z)
    {F : regular v.fixed} (hF : F ∈ v.U.Sym v.fixed)
    {t : ℕ} (ht : 1 ≤ t) (L : ℕ) (y : Tangent) :
    |⟪lift v (opposite v F L y).val,face v.system h z t 0⟫| ≤
      charge z * price v F 7 / radius (spot t 0 y)^6 := by
  have hr : 0 < radius (spot t 0 y) :=
    (Nat.cast_pos.mpr (show 0 < t from ht)).trans_le (height t le_rfl y)
  let d := radius (spot t 0 y)^6
  let A := (innerSL ℝ (face v.system h z t 0)).comp (lift v)
  have hs := (A.hasSum (reflected_sum v hF L y)).mul_left d
  have hc := (slice_summable v.fixed F 7).hasSum.mul_left (charge z)
  rw [le_div_iff₀ (pow_pos hr 6),mul_comm,← abs_of_nonneg (pow_pos hr 6).le,
    ← abs_mul,real_inner_comm,← Real.norm_eq_abs]
  refine hs.norm_le_of_bounded hc ?_
  intro n
  change ‖d * ⟪face v.system h z t 0,lift v (reflectedLayer v F L n y).val⟫‖ ≤ _
  rw [Real.norm_eq_abs,real_inner_comm]
  exact reflected_cost h v hz hl F ht L n y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end

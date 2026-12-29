module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Eigen

/-! A bounded input occupying a prescribed finite band is dilated
and projected back onto the unit sphere. The cubic rescaling
recovers the required state at a geometric rate set by the band. -/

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

open Critical.Interaction (radius)
open NonGaussian (betaChi)
open Recovery.Separation.Boundary (Markov)
open Recovery.Strong.Magnetic (info)
variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

open Stress.Insertion.Radial (Eigen Band UnitRadius flow band_mono)

local notation "G" => magneticExtension (normalizedKernel Q)

theorem shrink (t : Spacing) (ht : t.val ≤ 1) (F : Radial.interior Q 0 unit) :
    ∃ P : Radial.interior Q 0 unit, P.val = place s 0 t F.val ∧
      Radial.inward s 0 unit P = flow G Δ t.val (Radial.inward s 0 unit F) := by
  let X : Radial.interior Q 0 t := ⟨_,chamber_place s 0 t F.property⟩
  have h := Radial.nested s 0 (r := t) (R := unit) (t := t)
    (show t.val = 1*t.val from (one_mul _).symm) ht X
  refine ⟨⟨X.val,Shear.Net.Law.localSpace_mono _ _ ht X.property⟩,rfl,?_⟩
  rw [← inward_place s 0 t F]
  exact h

def ratio (n : ℕ) : Spacing := ⟨(1/2:ℝ)^n,show 0 < (1/2:ℝ)^n by positivity⟩

theorem ratio_unit (n : ℕ) : UnitRadius (ratio n).val :=
  ⟨(ratio n).property,pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem ratio_cancel (n : ℕ) : ((2:ℝ)^3)^n * ((ratio n).val)^3 = 1 := by
  show ((2:ℝ)^3)^n * ((1/2:ℝ)^n)^3 = 1
  rw [← pow_mul,mul_comm (3:ℕ),pow_mul,← mul_pow,← mul_pow]
  norm_num

variable {z y : space Q Δ} {p : ℕ}

include s in
theorem rate (hz : Eigen G Δ 3 z) (hy : y - z ∈ (Band G Δ ((3+3*p:ℕ):ℝ))ᗮ) (n : ℕ) :
    ‖z - ((2:ℝ)^3)^n • flow G Δ (ratio n).val y‖ ≤
      ‖y-z‖ * ((1/2:ℝ)^(3*p))^n := by
  have hd := Multiple.Expansion.orthogonal_decay s.geometry.conformal s.geometry.bounded
    (Nat.cast_nonneg _) (ratio_unit n) hy
  rw [Real.rpow_natCast] at hd
  have he : ((2:ℝ)^3)^n • flow G Δ (ratio n).val z = z := by
    rw [hz _ (ratio_unit n),Real.rpow_ofNat,smul_smul,ratio_cancel,one_smul]
  rw [norm_sub_rev]
  calc
    _ = ‖((2:ℝ)^3)^n • flow G Δ (ratio n).val (y-z)‖ := by rw [map_sub,smul_sub,he]
    _ ≤ ((2:ℝ)^3)^n * ((ratio n).val^(3+3*p)*‖y-z‖) := by
      rw [norm_smul_of_nonneg (by positivity : 0 ≤ ((2:ℝ)^3)^n)]
      exact mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by
      rw [← mul_assoc,pow_add,← mul_assoc,ratio_cancel,one_mul,mul_comm]
      change ‖y-z‖ * (((1/2:ℝ)^n)^(3*p)) = _
      rw [← pow_mul,← pow_mul,mul_comm n]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Opposite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Horizontal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Lateral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Contradiction

/-! Uniform area bounds for the reflected row and the testing
row. The projected error is charged only its actual matrix
element against a single test at normal height t. -/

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

theorem face_budget (hz : Eigen G Δ 3 z) (hl : Lowest z) :
    ∃ B ≥ (0:ℝ), ∀ t M, ‖row M (face s h z t)‖ ≤ B := by
  obtain ⟨B,hB,hb⟩ := all_rows (E := Radial.Ambient Q) (horizontal s h hz hl)
  exact ⟨B,hB,fun t => hb _ (face_pair s h z t)⟩

variable (v : Model Q Δ m A)

theorem regular_opposite (F : regular v.fixed) (L : ℕ) :
    stationary v.system (fun y => lift v (opposite v F L y).val) := by
  intro y
  dsimp only
  rw [lateral_opposite v F L y,lift_site]

theorem regular_error (F : regular v.fixed) (L : ℕ) :
    stationary v.system (fun y => forecast Q (lift v (error v F L y).val)) := by
  intro y
  dsimp only
  rw [lateral_error v F L y,lift_site,forecast_shift]

theorem opposite_budget (hz : Eigen G Δ 3 z) (hl : Lowest z)
    {F : regular v.fixed} (hF : F ∈ v.U.Sym v.fixed) :
    ∃ D ≥ (0:ℝ), ∀ t : ℕ, 1 ≤ t → ∀ L : ℕ, ∀ᶠ M in atTop,
      |⟪lift v (row M (opposite v F L)).val,row M (face v.system h z t)⟫| ≤
        D / (t:ℝ)^4 := by
  obtain ⟨B,hB,hb⟩ := vertical (mul_nonneg (charge_nonneg z) (price_nonneg v F 7))
  refine ⟨B+1,add_nonneg hB zero_le_one,fun t ht L => ?_⟩
  obtain ⟨hs,hd⟩ := hb t ht _ (opposite_cost h v hz hl hF ht L)
  have hm := (scan h v z t (lift v) _ (regular_opposite v F L) hs).abs
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  exact (hm.eventually (gt_mem_nhds (hd.trans_lt
    (div_lt_div_of_pos_right (lt_add_one B) (pow_pos ht' 4))))).mono fun _ hM => hM.le

def Saving (z : space Q Δ) (F : regular v.fixed) : Prop :=
  ∃ η > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ t : ℕ in atTop, ∀ L : ℕ, ∀ y : Tangent,
    |⟪forecast Q (lift v (error v F L y).val),face v.system h z t 0⟫| ≤
      C * ((t:ℝ)^(-1+η) * ((t:ℝ)^2 + ‖y‖^2)^(-2-η))

theorem error_budget {F : regular v.fixed} (he : Saving h v z F) :
    ∃ η > (0:ℝ), ∃ D ≥ (0:ℝ), ∀ᶠ t : ℕ in atTop, ∀ L : ℕ, ∀ᶠ M in atTop,
      |⟪forecast Q (lift v (row M (error v F L)).val),row M (face v.system h z t)⟫| ≤
        D * (t:ℝ)^(-3-η) := by
  obtain ⟨η,hη,C,hC,hc⟩ := he
  obtain ⟨B,hB,hb⟩ := upper hη
  refine ⟨η,hη,C*B+1,by positivity,?_⟩
  filter_upwards [hc,eventually_ge_atTop 1] with t ht ht'
  intro L
  have ht₁ : 1 ≤ (t:ℝ) := by exact_mod_cast ht'
  obtain ⟨hs,hd⟩ := hb t ht₁
  let f := fun y => ⟪forecast Q (lift v (error v F L y).val),face v.system h z t 0⟫
  have hx : Summable f := (hs.mul_left C).of_norm_bounded fun y => by
    rw [Real.norm_eq_abs]; exact ht L y
  have hm := (scan h v z t ((forecast Q).comp (lift v)) _ (regular_error v F L) hx).abs
  have hu : |∑' y, f y| < (C*B+1)*(t:ℝ)^(-3-η) := by
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hx.norm).trans_lt ?_
    refine (hx.norm.tsum_le_tsum (fun y => ?_) (hs.mul_left C)).trans_lt ?_
    · rw [Real.norm_eq_abs]; exact ht L y
    rw [tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left hd hC).trans_lt ?_
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right (lt_add_one _) (Real.rpow_pos_of_pos
      (zero_lt_one.trans_le ht₁) _)
  exact (hm.eventually (gt_mem_nhds hu)).mono fun _ hM => hM.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end

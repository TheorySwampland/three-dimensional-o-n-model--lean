module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile

/-!
# The two radial endpoints

Use reciprocal widths p and 256ⁿp. The scaled inverted points are
outside the cube of radius 96 in the outer units, and the original
points lie strictly inside the cube of radius two in the inner units.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Endpoint

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open scoped Topology

open QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

open Insertion.Radial

def outerWidth (p : ℕ+) (n : ℕ) : ℕ+ :=
  ⟨Wall.s p.val n, Nat.mul_pos (pow_pos (by decide) _) p.pos⟩

theorem grows (n : ℕ) : Tendsto (fun p => outerWidth p n) atTop atTop := by
  refine tendsto_atTop_mono ?_ tendsto_id
  intro p
  exact Nat.le_mul_of_pos_left p.val (show 0 < 256 ^ n from pow_pos (by decide) _)

theorem outer_mesh (p : ℕ+) (n : ℕ) :
    (inverseWidth (outerWidth p n)).val = (1 / 256 : ℝ) ^ n * (inverseWidth p).val := by
  change ((256 ^ n * p.val : ℕ) : ℝ)⁻¹ = (1 / 256 : ℝ) ^ n * (p.val : ℝ)⁻¹
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_inv, one_div, inv_pow]

def inner (z : Spacing → Spacing) (p : ℕ+) (y : Word) : Observable :=
  raw z p y.label y.point

def outer (z : Spacing → Spacing) (p : ℕ+) (x : Word) : Observable :=
  raw z p x.label ((256 : ℝ) • x.outer)

theorem inner_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist) (y : Word) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ p in atTop, ∃ F,
      Represents ν (box (2*p.val) : Set Site) F (inner z p y) A := by
  refine representatives hν hS h ht y.label y.distinct
    (U := {u | ‖u‖ < 2}) (isOpen_lt continuous_norm continuous_const) ?_ _ ?_
  · intro i
    exact ((Collision.norm_le_radius _).trans_lt (y.inside i)).trans one_lt_two
  intro p u hu
  have he : ‖position (inverseWidth p) u‖ = (p.val : ℝ)⁻¹ * ‖u‖ :=
    norm_sample_site _ _
  change ‖position (inverseWidth p) u‖ < 2 at hu
  rw [he, inv_mul_lt_iff₀ (Nat.cast_pos.mpr p.pos)] at hu
  apply mem_box_norm.mpr
  simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_comm (p.val : ℝ)] using hu.le

theorem outer_injective (x : Word) : Function.Injective ((256 : ℝ) • x.outer) :=
  fun _ _ h => x.outer_distinct (smul_right_injective _ (by norm_num : (256 : ℝ) ≠ 0) h)

theorem outer_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist) (x : Word) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ p in atTop, ∃ G,
      Represents ν (box (96*p.val) : Set Site)ᶜ G (outer z p x) B := by
  refine representatives hν hS h ht x.label (outer_injective x)
    (U := {u | 96 < ‖u‖}) (isOpen_lt continuous_const continuous_norm) ?_ _ ?_
  · intro i
    change 96 < ‖(256 : ℝ) • x.outer i‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 256)]
    linarith only [(x.outside i).trans_le (Collision.Ring.radius_le_two_norm _)]
  intro p u hu hm
  have he : ‖position (inverseWidth p) u‖ = (p.val : ℝ)⁻¹ * ‖u‖ :=
    norm_sample_site _ _
  change 96 < ‖position (inverseWidth p) u‖ at hu
  rw [he, lt_inv_mul_iff₀ (Nat.cast_pos.mpr p.pos)] at hu
  apply hu.not_ge
  simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_comm (p.val : ℝ)] using mem_box_norm.mp hm

theorem disjoint (p : ℕ+) (n : ℕ) :
    Disjoint (box (2*p.val) : Set Site) (box (96*(outerWidth p n).val) : Set Site)ᶜ := by
  have hp : p.val ≤ (outerWidth p n).val :=
    Nat.le_mul_of_pos_left _ (show 0 < 256 ^ n from pow_pos (by decide) _)
  exact Set.disjoint_left.mpr fun _ h h' => h' (Cut.box_subset (by omega) h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Endpoint
end

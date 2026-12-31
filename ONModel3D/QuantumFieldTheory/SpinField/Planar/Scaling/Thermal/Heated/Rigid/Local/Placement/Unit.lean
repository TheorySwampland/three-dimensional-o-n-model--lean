module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Pair

/-! At any fixed positive fraction of the row scale one may charge the original
magnetic and thermal units, uniformly in the radius and the coordinate direction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical Filter Stress
open Detect (Row)
open NonGaussian (betaChi)
open Length.Weak (level)
open Heated.Insertion (Base centered centered_continuous centered_depends)
open Heated.Insertion.Difference (frozen)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {t : ℝ}

theorem unit_bound (b : Base ν S hS p) (ht : 0 < t) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ n r : ℕ, 0 < r → r ≤ n → t*n ≤ (r:ℝ) →
    ∀ μ, Row (temperature betaChi (Unit.T ν) n 1) μ →
      let β := temperature betaChi (Unit.T ν) n 1
      level β r ^ 4 ≤ C * level β n ^ 4 ∧
        ∀ j, Price β r (centered μ j) (D * Unit.p ν n) := by
  obtain ⟨B,hB,hb⟩ := Ground.high_bond b
  obtain ⟨a,H,ha,_,hH,hh⟩ := Heated.Insertion.unit_ratio b.free b.nonzero b.recovers
  have hH' := zero_lt_one.trans_le hH
  refine ⟨(t⁻¹^3)^2,B*(H*t⁻¹^a),by positivity,by positivity,?_⟩
  intro n r hr hn htr μ hμ β
  have hn' := hr.trans_le hn
  have ht' : (n:ℝ)/r ≤ t⁻¹ := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hr),le_inv_mul_iff₀ ht]
    exact htr
  constructor
  · have h := (Sequence.level_bound (Length.in_band hμ.band) hr hn).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht' 3) (sq_nonneg _))
    have hu := pow_le_pow_left₀ (sq_nonneg _) h 2
    rw [mul_pow,← pow_mul (level _ r),← pow_mul (level _ n)] at hu
    exact hu
  intro j
  refine ⟨centered_continuous _ _,Fixed.dependsOn_box_mono hr (centered_depends _ _),?_⟩
  have h := hb n hn' 1 ⟨zero_le_one,le_rfl⟩ μ hμ j r hr
  rw [frozen,min_eq_left hn] at h
  refine h.trans ?_
  rw [mul_assoc B]
  exact mul_le_mul_of_nonneg_left ((hh r n hr hn).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) ht' (zero_le_one.trans ha.le)) hH'.le)
        (Unit.p_nonneg ..))) hB.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement

module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Reading
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Rotation
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Signed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute.Difference
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground.Nested

/-! The tests at a fixed inner radius are centered scalar readings.
Their signed combinations keep both symmetries, and the starting
prediction costs at most the sum of the absolute coefficients times
a fixed multiple of the two original bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line

open QuantumFieldTheory.SpinField Planar.Scaling.Thermal Synchronous
open NonGaussian (betaChi)
open Heated.Rigid.Truncate (high high_nonneg)
open Heated.Rigid.Substitute (high_sub)
open Heated.Rigid.Ground (high_smul)

structure Good (ν : State) (r : ℕ) (M : ℝ) (X : Reading) : Prop where
  scalar : Unit.Scalar X
  mean : E ν X = 0
  support : DependsOn X (box r : Set Site)
  initial : high betaChi 128 X r ≤ M

def test (ν : State) (N : ℕ → ℕ) (s : Rate) (i : ℕ) (V : Projection.Space ν) : Prop :=
  ‖V‖ ≤ s.M ∧ ∃ X : Reading, V = Projection.vec ν X ∧ Good ν (2^s.t*N i) s.M X

variable {ν : State} {r : ℕ} {M K L a b : ℝ} {X Y : Reading}

private theorem paid (h : Good ν r M X) (hm : M ≤ K) (ha : |a| ≤ L) :
    high betaChi 128 (a • X : Reading) r ≤ K * L := by
  rw [show high betaChi 128 (a • X : Reading) r = |a| * high betaChi 128 X r from
    high_smul betaChi r (by decide) a X, mul_comm]
  exact mul_le_mul (h.initial.trans hm) ha (abs_nonneg _) ((high_nonneg ..).trans
    (h.initial.trans hm))

theorem Good.combine (hx : Good ν r M X) (hy : Good ν r K Y) (hab : |a| + |b| ≤ L) :
    Good ν r (4 * max M K * L) (a • X - b • Y) := by
  constructor
  · intro U σ
    simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,hx.scalar U,hy.scalar U]
  · simp only [map_sub,map_smul,hx.mean,hy.mean,smul_zero,sub_zero]
  · intro σ τ h
    simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,hx.support h,hy.support h]
  · rw [mul_assoc]
    have h₁ := paid hx (le_max_left M K) ((le_add_of_nonneg_right (abs_nonneg b)).trans hab)
    have h₂ := paid hy (le_max_right M K) ((le_add_of_nonneg_left (abs_nonneg a)).trans hab)
    exact high_sub (a • X : Reading).continuous (b • Y : Reading).continuous
      ((high_nonneg ..).trans h₁) h₁ h₂

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line
end

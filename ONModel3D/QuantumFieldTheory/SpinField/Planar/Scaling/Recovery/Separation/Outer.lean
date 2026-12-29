module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Form
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-! # Controlling paths that leave a large physical cube -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation

open MeasureTheory Filter
open Critical Scaling NonGaussian QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}

open Threshold (axial axial_upper axial_nonneg boxSum_pos boxSum_scale)
open Current.Lattice.Layer (mesh)

theorem axial_scale (hν : IsFreeBoundaryState betaChi ν) {M r : ℕ} (hM : 0 < M)
    (hr : 0 < r) :
    axial ν (M*r) ≤ pointDecayConstant * slidingConstant * boxSum ν r / (M * (r:ℝ)^3) := by
  have hc := pointDecayConstant_pos
  have hM' : 0 < (M:ℝ) := by positivity
  have hr' : 0 < (r:ℝ) := by positivity
  have hu := boxSum_scale hν hr (Nat.le_mul_of_pos_left r hM)
  refine (axial_upper hν (Nat.mul_pos hM hr)).trans ?_
  rw [Nat.cast_mul] at hu ⊢
  calc
    _ = pointDecayConstant * (boxSum ν (M*r) / ((M:ℝ)*r)^2) / ((M:ℝ)*r) := by
      field_simp
    _ ≤ pointDecayConstant * (slidingConstant * (boxSum ν r / (r:ℝ)^2)) / ((M:ℝ)*r) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu hc.le) (by positivity)
    _ = _ := by field_simp

theorem axial_unit (hν : IsFreeBoundaryState betaChi ν) {A : ℝ} (hA : 0 < A)
    {b : Spacing} (hu : mesh z b ≤ A * Critical.amplitude ν (meshRadius b))
    {M : ℕ} (hM : 0 < M) :
    (z b).val ^ 2 * axial ν (M * meshRadius b) ≤
      64 * A^2 * pointDecayConstant * slidingConstant / M := by
  let r := meshRadius b
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr (meshRadius_pos b)
  have hx : 0 < boxSum ν r := boxSum_pos hν r
  have hy : 0 < Critical.amplitude ν r := inv_pos.mpr (Real.sqrt_pos.mpr (by
    change 0 < (r:ℝ)^3 * boxSum ν r
    positivity))
  have hb : 1 ≤ 2*(r:ℝ)*b.val := by
    have h₁ := (inv_le_iff_one_le_mul₀ hr).mp (inv_meshRadius_le b)
    linarith only [h₁]
  have hz : (z b).val ≤ (2*(r:ℝ))^3 * (A * Critical.amplitude ν r) := by
    refine (le_mul_of_one_le_left (z b).property.le (one_le_pow₀ hb (n := 3))).trans ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  have ht : Critical.amplitude ν r ^ 2 * ((r:ℝ)^3 * boxSum ν r) = 1 :=
    amplitude_sq_mul (Mesh.input_of_free hν).positive.twoPoint_nonneg (meshRadius_pos b)
  refine (mul_le_mul (pow_le_pow_left₀ (z b).property.le hz 2)
    (axial_scale hν hM (meshRadius_pos b)) (axial_nonneg hν _) (sq_nonneg _)).trans_eq ?_
  conv_rhs => rw [← mul_one (_ / (M:ℝ)),← ht]
  unfold r
  have h₀ : 0 < (meshRadius b:ℝ) := hr
  field_simp
  ring

theorem axial_small (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ i in atTop,
      (z (a i)).val^2 * axial ν (M * meshRadius (a i)) ≤ η := by
  obtain ⟨A,hA,hu⟩ := unit hν hS ha h hμ
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (64 * A^2 * pointDecayConstant * slidingConstant / η))
  filter_upwards [hn,eventually_gt_atTop 0] with M hM hp
  filter_upwards [hu] with i hi
  refine (axial_unit hν hA hi hp).trans ?_
  rw [div_le_iff₀ (by positivity : 0 < (M:ℝ)),mul_comm η]
  exact (div_le_iff₀ hη).mp hM

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation
end

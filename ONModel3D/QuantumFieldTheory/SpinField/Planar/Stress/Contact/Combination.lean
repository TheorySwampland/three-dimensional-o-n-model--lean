module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Sample
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Change

/-! A linear relation on the readings at each center passes through the
expectation and the lattice sum. Compact support supplies summability at
every positive spacing, with no separation between the windows. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.Lattice.MaximalCorrelation (translate)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {Δ B : ℝ} {z : Spacing → Spacing} {D D' : Calibration}

/-- Exact linear change of the tensor reading at a fixed mesh. The scalar
multipliers may depend on this mesh but must be independent of position. -/
theorem smeared_combination (hS : IsRawField S) {a : Spacing} {k k' : ℕ}
    {W W' : Part → Width} {n : ℕ} {f : Fin n → SpinTest 2} (hf : ∀ i, HasCompactSupport ⇑(f i))
    {A P Q : Point 2 → Tensor} (hP : HasCompactSupport P) (hQ : HasCompactSupport Q)
    {u v : ℝ}
    (he : ∀ y, readTensor Δ B z D' a k' (A y) W' =
      u • readTensor Δ B z D a k (P y) W + v • readTensor Δ B z D a k (Q y) W) :
    smeared ν S Δ B z D' a k' W' f A =
      u * smeared ν S Δ B z D a k W f P + v * smeared ν S Δ B z D a k W f Q := by
  classical
  let magnetic : Observable := fun σ => ∏ i, (z a).val * S a σ (f i)
  let F (d : Calibration) (j : ℕ) (w : Part → Width) (H : Point 2 → Tensor)
      (x : Site) : Observable := fun σ =>
    readTensor Δ B z d a j (H (position a x)) w (translate x σ) * magnetic σ
  let L (d : Calibration) (j : ℕ) (w : Part → Width) (H : Point 2 → Tensor) (x : Site) :=
    a.val ^ 3 * ∫ σ, F d j w H x σ ∂ν.toMeasure
  have hm : IsBoundedObservable magnetic :=
    .of_continuous (continuous_finsetProd _ fun i _ =>
      continuous_const.mul (continuous_raw_compact hS a (hf i)))
  have hi (H : Point 2 → Tensor) (x : Site) : Integrable (F D k W H x) ν.toMeasure :=
    (((readTensor_bounded Δ B z D a k (H (position a x)) W).translate x).mul hm).integrable ν
  have hs {H : Point 2 → Tensor} (hH : HasCompactSupport H) : Summable (L D k W H) := by
    refine summable_of_ne_finset_zero (s := (finite_position_support a hH).toFinset)
      fun x hx => ?_
    have hz : H (position a x) = 0 := by
      by_contra hn
      exact hx ((finite_position_support a hH).mem_toFinset.mpr hn)
    simp only [L, F, hz, readTensor_zero, Pi.zero_apply, zero_mul, integral_zero, mul_zero]
  change ∑' x, L D' k' W' A x = u * ∑' x, L D k W P x + v * ∑' x, L D k W Q x
  rw [← tsum_mul_left, ← tsum_mul_left, ← ((hs hP).mul_left u).tsum_add ((hs hQ).mul_left v)]
  refine tsum_congr fun x => ?_
  have h : F D' k' W' A x = fun σ => u * F D k W P x σ + v * F D k W Q x σ := by
    funext σ
    simp only [F, he, Pi.smul_apply, smul_eq_mul, Pi.add_apply, add_mul, mul_assoc]
  unfold L
  rw [h, integral_add ((hi P x).const_mul u) ((hi Q x).const_mul v),
    integral_const_mul, integral_const_mul, mul_add, mul_left_comm _ u, mul_left_comm _ v]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end

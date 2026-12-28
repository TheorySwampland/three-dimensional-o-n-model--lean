module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange.Tag
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Radial

/-! Rescale the real transverse comparison to physical lines, then
sum the second endpoint with the actual field. The proof never
divides by a leg, and hence includes disconnected components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange

open MeasureTheory NonGaussian Bridge
open Scaling.Thermal.Length
open scoped ENNReal
open Trail (line Radius)


variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    {f : I → ℝ} (hf : 0 ≤ f) {u : ℝ}

theorem single_triangle (q : Radius I) (hu : 0 ≤ u) (i x y z : I) :
    let F := partition G hf u
    line G z i F q * line G x i (line G y i F) q ≤
      2 * (line G y i F q * line G x i (line G z i F) q +
        line G x i F q * line G z i (line G y i F) q) := by
  dsimp only
  rw [← Radial.double G hf q hu x y i,← Radial.double G hf q hu x z i,
    ← Radial.double G hf q hu z y i,← Radial.single G hf q hu z i,
    ← Radial.single G hf q hu y i,← Radial.single G hf q hu x i]
  have h := Matrix.triangle (matrix_symm G q) (matrix_nonneg G q) (vector_zero f q u) i x y z
  have hc : 0 ≤ 8 * Real.sqrt (q.val x) * Real.sqrt (q.val y) *
      Real.sqrt (q.val z) * Real.sqrt (q.val i) * q.val i := by
    exact mul_nonneg (by positivity) (q.property.1 i)
  dsimp only at h
  convert mul_le_mul_of_nonneg_left h hc using 1 <;> ring!

theorem routed (q : Radius I) (hu : 0 ≤ u) (i x z : I) :
    let F := partition G hf u
    line G z i F q * line G x i (endAt G f i F) q ≤
      2 * (endAt G f i F q * line G x i (line G z i F) q +
        line G x i F q * line G z i (endAt G f i F) q) := by
  dsimp only
  rw [endAt,Trail.reverse G (fun y => f y / 2) i]
  simp only [map_sum,map_smul,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
    Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have ht := mul_le_mul_of_nonneg_left (single_triangle G hf q hu i x y z)
    (div_nonneg (hf y) zero_le_two)
  linarith only [ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange
end

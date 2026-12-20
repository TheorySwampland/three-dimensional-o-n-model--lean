module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.FieldPartition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.SheetIntegral
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.SheetEnergy

/-! Comparison of the skew torus with two independent ordinary tori,
continuity/periodic.md, line 48. The estimate is uniform in the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Face

open QuantumFieldTheory.SpinField.Critical (SkewTorus skewProjection)
open QuantumFieldTheory.SpinField.Critical.Activation (fieldFactor)

variable {N : ℕ+} (k : ℕ) {i j : Fin 3} {ε : ℤ}
    (hij : i ≠ j) (hε : ε = 1 ∨ ε = -1)

include hij hε in
theorem sheet_logPartition (β : ℝ) (e : Fin N) (h : ℝ) :
    |logPartition β (skewProjection k i j ε) e h -
      2 * logPartition β (dyadicProjection k) e h| ≤
        8 * |β| * (↑(2^(k+2) : ℕ) : ℝ)^2 := by
  let q := skewProjection k i j ε
  let p := dyadicProjection k
  let s := sheetEquiv k hij hε
  let g (η : PeriodicConfig N (SkewTorus k j)) :=
    ∑ b : Fin 2, fieldExponent β p e h (fun x => η (s (b,x)))
  have hg : Continuous g := continuous_finsetSum _ fun b _ =>
    (continuous_fieldExponent β p e h).comp (continuous_pi fun x => continuous_apply (s (b,x)))
  have he : Real.log (∫ η, Real.exp (g η) ∂spinProduct N (SkewTorus k j)) =
      2 * logPartition β p e h := by
    simp_rw [g, Real.exp_sum]
    rw [integral_sheet N s (fun ξ => Real.exp (fieldExponent β p e h ξ)),Real.log_pow,
      Nat.cast_ofNat]
    rfl
  have hm (η : PeriodicConfig N (SkewTorus k j)) :
      |fieldExponent β q e h η - g η| ≤ 8 * |β| * (↑(2^(k+2) : ℕ) : ℝ)^2 := by
    unfold g fieldExponent
    rw [sheetTotal_eq k hij hε e η,Finset.sum_add_distrib,← Finset.mul_sum,
      ← Finset.mul_sum,add_sub_add_left_eq_sub,← mul_sub,abs_mul]
    exact (mul_le_mul_of_nonneg_left (sheetEnergy_le k hij hε η)
      (abs_nonneg β)).trans_eq (by ring)
  change |logPartition β q e h - 2 * logPartition β p e h| ≤ _
  rw [← he,abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add.mpr (log_integral_exp_le (continuous_fieldExponent β q e h) hg
    (fun η => (abs_sub_le_iff.mp (hm η)).1)),
    sub_le_iff_le_add.mpr (log_integral_exp_le hg (continuous_fieldExponent β q e h)
    (fun η => (abs_sub_le_iff.mp (hm η)).2))⟩

include hij hε in
theorem sheet_log_fieldFactor (β : ℝ) (e : Fin N) (h : ℝ) :
    2 * Real.log (fieldFactor β (dyadicProjection k) e h) ≤
      Real.log (fieldFactor β (skewProjection k i j ε) e h) +
        16 * |β| * (↑(2^(k+2) : ℕ) : ℝ)^2 := by
  rw [log_fieldFactor,log_fieldFactor]
  linarith only [(abs_le.mp (sheet_logPartition k hij hε β e h)).1,
    (abs_le.mp (sheet_logPartition k hij hε β e 0)).2]

end Face

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end

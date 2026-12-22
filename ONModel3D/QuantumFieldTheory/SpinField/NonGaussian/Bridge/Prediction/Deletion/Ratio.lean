module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Word
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.RotorOrder

/-! Compare the vacuum factors on a deleted graph and its original. The angular partition lattice inequality applies edge by edge to the two sets of remaining radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction

open MeasureTheory Filter
open scoped ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) {q r : I → ℝ}

private theorem factor_gap {c x y u v : ℝ} (hc : 0 ≤ c)
    (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    c * x * y - c * (u*x) * (v*y) ≤ c - c * u * v := by
  have h := mul_nonneg hc (mul_nonneg
    (sub_nonneg.mpr ((mul_le_of_le_one_left hy hx').trans hy')) (sub_nonneg.mpr ((mul_le_of_le_one_left hv hu').trans hv')))
  linarith only [h]

omit [DecidableEq I] in
theorem vacuum_cross (hq : 0 ≤ q) (hQ : q ≤ 1) (hr : 0 ≤ r) (hR : r ≤ 1) :
    vacuum g r * vacuum g q ≤ vacuum g (q*r) * vacuum g 1 := by
  have hs (i : I) : 0 ≤ q i := hq i
  have ht (i : I) : 0 ≤ r i := hr i
  have hu (i : I) : Real.sqrt (q i) ≤ 1 := Real.sqrt_le_one.mpr (hQ i)
  have hv (i : I) : Real.sqrt (r i) ≤ 1 := Real.sqrt_le_one.mpr (hR i)
  refine OrderedPhase.Radial.rotor_partition_lattice g.charge (g.weaken_nonneg (q*r))
    (g.weaken_mono (show q*r ≤ r from fun i => mul_le_of_le_one_left (ht i) (hQ i)))
    (g.weaken_mono (show q*r ≤ q from fun i => mul_le_of_le_one_right (hs i) (hR i))) ?_
  intro e
  simp only [Pi.sub_apply,Graph.weaken_one,Graph.weaken,Pi.mul_apply,Real.sqrt_mul (hs _)]
  exact factor_gap (g.nonneg e) (hv _) (Real.sqrt_nonneg _) (hv _)
    (hu _) (Real.sqrt_nonneg _) (hu _)

omit [DecidableEq I] in
theorem vacuum_fraction (hq : 0 ≤ q) (hQ : q ≤ 1) (hr : 0 ≤ r) (hR : r ≤ 1) :
    (ENNReal.ofReal (vacuum g 1))⁻¹ * ENNReal.ofReal (vacuum g r) ≤
      (ENNReal.ofReal (vacuum g q))⁻¹ * ENNReal.ofReal (vacuum g (q*r)) := by
  have he := (div_le_div_iff₀ (vacuum_pos g 1) (vacuum_pos g q)).mpr
    (vacuum_cross g hq hQ hr hR)
  have h := ENNReal.ofReal_le_ofReal he
  rwa [ENNReal.ofReal_div_of_pos (vacuum_pos g 1),ENNReal.ofReal_div_of_pos (vacuum_pos g q),
    ENNReal.div_eq_inv_mul,ENNReal.div_eq_inv_mul] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction
end

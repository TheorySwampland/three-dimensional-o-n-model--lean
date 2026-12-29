module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Weight.Event

/-! A frozen bit gives zero entropy in every finite volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bit

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy Matrix

variable {μ : ProbabilityMeasure (Bit → Bool)} {i : Bit} {a : Bool}

theorem frozen (h : ∀ᵐ z ∂μ.toMeasure, z i = a) (U : Finset Bit) :
    finiteEntropy μ U {i} ≤ 0 := by
  let T := U \ {i}
  let A := Matrix.reindex (index i) (index i) (reduction μ {i} T)
  have hp : A.PosSemidef := (reduction_posSemidef μ {i} T).submatrix (index i).symm
  have ht : A.trace = 1 := by unfold A; rw [trace_reindex,reduction_trace]
  have hm (b : Bool) (hb : a ≠ b) : reduction μ {i} T (value i b) (value i b) = 0 := by
    rw [reduction_diag]
    have he : cylinder (value i b) =ᵐ[μ.toMeasure] (∅ : Set (Bit → Bool)) := by
      filter_upwards [h] with z hz
      rw [Weight.value_iff,hz]
      simp [hb]
    rw [measureReal_congr he,measureReal_empty]
  have hf : UniqueCFT.Entropy.entropy A ≤ 4*0 := by
    apply matrix hp ht le_rfl
    have hh : A 0 0 * A 1 1 = 0 := by
      cases a
      · exact mul_eq_zero_of_right _ (hm true (by decide))
      exact mul_eq_zero_of_left (hm false (by decide)) _
    rw [det_fin_two,hh,zero_pow (by decide),zero_sub]
    exact neg_nonpos.mpr (mul_nonneg (reduction_nonneg μ T _ _) (reduction_nonneg μ T _ _))
  simpa only [A,entropy_reindex,T,finiteEntropy,mul_zero] using hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bit
end

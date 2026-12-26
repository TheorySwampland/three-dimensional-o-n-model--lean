module

public import ONModel3D.StatisticalMechanics.Cylinder.Vacuum.Modulus
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-! The transfer norm is positive and attained at a nonzero eigenvalue.
Compactness yields a continuous eigenfunction at this spectral point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum

open MeasureTheory
open FixedCenter.Large
open scoped InnerProductSpace ComplexConjugate

variable {N L : ℕ+} {β r : ℝ}

theorem T_ne_zero (N L : ℕ+) (β : ℝ) : T N L β ≠ 0 := by
  obtain ⟨s⟩ := nonempty N L
  have ho : (1 : Wave N L) ≠ 0 := fun h => one_ne_zero (α := ℂ) (DFunLike.congr_fun h s)
  intro h
  have he : B N L β (magnitude 1) = 0 := by
    apply lift_injective N L
    rw [← T_lift,h, zero_apply, map_zero]
  have hz := norm_B_magnitude β (1 : Wave N L) s
  rw [he, ContinuousMap.zero_apply, norm_zero] at hz
  exact (major_pos β ho s).ne hz

theorem norm_T_pos (N L : ℕ+) (β : ℝ) : 0 < ‖T N L β‖ := norm_pos_iff.mpr (T_ne_zero N L β)

theorem norm_eigen_le {z : ℂ} {f : Wave N L} (hf : f ≠ 0) (he : B N L β f = z • f) :
    ‖z‖ ≤ ‖T N L β‖ := by
  have hh : lift f ≠ 0 := fun h => hf (lift_injective N L (h.trans (map_zero lift).symm))
  have hi := (T N L β).le_opNorm (lift f)
  rw [T_lift, he, map_smul, norm_smul] at hi
  exact le_of_mul_le_mul_right hi (norm_pos_iff.mpr hh)

theorem attains (N L : ℕ+) (β : ℝ) :
    ∃ (z : ℂ) (f : Wave N L), ‖z‖ = ‖T N L β‖ ∧ f ≠ 0 ∧ B N L β f = z • f := by
  have : Nontrivial (Space N L →L[ℂ] Space N L) := ⟨⟨_,_,T_ne_zero N L β⟩⟩
  obtain ⟨z,hz,hz'⟩ := spectrum.exists_eNorm_eq_spectralRadius (T N L β)
  rw [(T N L β).spectralRadius_eq_eNorm (selfAdjoint N L β)] at hz'
  have hm : ‖z‖ = ‖T N L β‖ := by
    simpa only [toReal_eNorm] using congrArg ENNReal.toReal hz'
  have hp : z ≠ 0 := norm_pos_iff.mp ((norm_T_pos N L β).trans_eq hm.symm)
  obtain ⟨x,hx⟩ := (IsCompactOperator.hasEigenvalue_iff_mem_spectrum (compact_T N L β) hp).mpr hz
    |>.exists_hasEigenvector
  obtain ⟨f,hf,he⟩ := continuous_rep (β := β) hp hx.apply_eq_smul
  refine ⟨z,f,hm,?_,he⟩
  intro h
  exact hx.2 (hf.symm.trans (by rw [h,map_zero]))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum
end

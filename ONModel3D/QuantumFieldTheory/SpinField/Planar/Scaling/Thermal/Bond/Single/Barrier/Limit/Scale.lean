module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Limit.UnitBound
import ONModel3D.StatisticalMechanics.FiniteVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recover the full barrier by the quadratic homogeneity of both comparisons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Limit

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open scoped InnerProductSpace

variable {ν : State} {S : LatticeFamily} {hS : IsRawField S} {f : RealTest}

private theorem pair_smul (ν : State) (R c : ℝ) (Z : Observable) :
    copyPair ν R (c • Z) (c • Z) = c ^ 2 * copyPair ν R Z Z := by
  have he (σ : SpinConfiguration 2) :
      resample betaChi (ball R) (c • Z) σ = c * resample betaChi (ball R) Z σ := by
    unfold resample
    rw [← integral_volumeLaw, ← integral_volumeLaw]
    simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul]
  unfold copyPair
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [ContinuousMap.smul_apply, smul_eq_mul, he]
  ring

private theorem scale_cost {Q : FieldLaw 2} {F : Bond.Test} {r B c : ℝ}
    (hc : 0 < c) (h : Cost (probe Q (c • F)) r B) :
    Cost (probe Q F) r (B / c ^ 2) := by
  intro Y hY
  have ho : Outside r (c • Y) := fun ω η he =>
    congrArg (fun s : ℝ => c * s) (hY ω η he)
  have hp (G : Bond.Test) : probe Q (c • G) = c • probe Q G :=
    map_smul (BoundedContinuousFunction.toLp 2 Q.toMeasure ℝ) c G
  have hh := h _ ho
  rw [hp, hp, real_inner_smul_left, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs] at hh
  apply (le_div_iff₀ (sq_pos_of_pos hc)).mpr
  linarith only [hh]

theorem scale (h : UnitBound ν hS f) : Barrier ν hS f := by
  intro u hu ht Q hQ F b r B hF hb hb' hr hr' hcost ε hε
  let c := max 1 ‖F‖
  let G := c⁻¹ • F
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hc' := sq_pos_of_pos hc
  have he : c • G = F := smul_inv_smul₀ hc.ne' F
  have hg : ‖G‖ ≤ 1 := by
    rw [show G = c⁻¹ • F from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
    exact (inv_mul_le_iff₀ hc).mpr ((le_max_right ..).trans_eq (mul_one c).symm)
  have ha : Annular b G := fun ω η hh =>
    congrArg (fun s : ℝ => c⁻¹ * s) (hF ω η hh)
  have hs : Cost (probe Q G) r (B / c ^ 2) := scale_cost hc (by rwa [he])
  filter_upwards [h u hu ht Q hQ G b r _ hg ha hb hb' hr hr' hs _
    (div_pos hε hc')] with i hi
  let Z := sample ν hS f (reciprocal (u i) (hu i)) G
  have hm := mul_le_mul_of_nonneg_left hi hc'.le
  rw [mul_add, mul_div_cancel₀ _ hc'.ne', mul_div_cancel₀ _ hc'.ne'] at hm
  rw [← he]
  change copyPair ν (width 1 (u i)) (c • Z) (c • Z) ≤ B + ε
  rw [pair_smul]
  exact hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Limit
end

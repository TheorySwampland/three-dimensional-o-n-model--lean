module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Interpolate the bounded and quadratic costs of one linear
functional, while keeping the observable in its original record. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {J : MeasurableSpace Ω}

omit [IsProbabilityMeasure ρ] in
private theorem norm_pow_integral {f : Ω → ℝ} (hf : AEStronglyMeasurable[mΩ] f ρ)
    {p : ℕ} (hp : 0 < p) : lpNorm f p ρ ^ p = ∫ ω, ‖f ω‖^p ∂ρ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp) hf,ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast]
  exact Real.rpow_inv_natCast_pow (integral_nonneg fun _ => by positivity) hp.ne'

theorem interpolation_cut (hJ : J ≤ mΩ) (L : Lp ℝ 2 ρ →L[ℝ] ℝ)
    {A B u : ℝ} (hB : 0 ≤ B) (hu : 0 < u)
    (hbounded : ∀ X : Lp ℝ 2 ρ, AEStronglyMeasurable[J] X ρ →
      (∀ᵐ ω ∂ρ, |X ω| ≤ 1) → |L X| ≤ A)
    (h₂ : ∀ X : Lp ℝ 2 ρ, AEStronglyMeasurable[J] X ρ → |L X| ≤ B * ‖X‖)
    {X : Lp ℝ 2 ρ} (hX : AEStronglyMeasurable[J] X ρ)
    {p : ℕ} (hp : 2 ≤ p) (hXp : MemLp X p ρ) :
    |L X| ≤ A*u + B * (u^(1-(p:ℝ)/2) * lpNorm X p ρ ^ ((p:ℝ)/2)) := by
  let f := hX.mk X
  let g (ω : Ω) := if |f ω| ≤ u then f ω else 0
  let k (ω : Ω) := f ω - g ω
  have hf : Measurable[J] f := hX.stronglyMeasurable_mk.measurable
  have hg : Measurable[J] g := by
    let _ : MeasurableSpace Ω := J
    exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hf) measurable_const)
      hf measurable_const
  have hk : Measurable[J] k := hf.sub hg
  have hG : MemLp g 2 ρ := MemLp.of_bound (hg.aestronglyMeasurable.mono hJ) u
    (.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      dsimp only [g]
      split_ifs with hw
      · exact hw
      · simpa only [abs_zero] using hu.le)
  have hf₂ : MemLp f 2 ρ := MemLp.ae_eq hX.ae_eq_mk (Lp.memLp X)
  have hfₚ : MemLp f p ρ := MemLp.ae_eq hX.ae_eq_mk hXp
  let hK := hf₂.sub hG
  let Y := hG.toLp g
  let Z := hK.toLp k
  have hY : ⇑Y =ᵐ[ρ] g := hG.coeFn_toLp
  have hZ : ⇑Z =ᵐ[ρ] k := hK.coeFn_toLp
  have hXY : X = Y+Z := by
    apply Lp.ext
    filter_upwards [hX.ae_eq_mk,hY,hZ,Lp.coeFn_add Y Z] with ω hf₀ hy hz hw
    rw [hf₀,hw,Pi.add_apply,hy,hz]
    dsimp only [k]
    ring
  have hYJ : AEStronglyMeasurable[J] Y ρ := hg.aestronglyMeasurable.congr hY.symm
  have hZJ : AEStronglyMeasurable[J] Z ρ := hk.aestronglyMeasurable.congr hZ.symm
  have hsmall : |L Y| ≤ A*u := by
    let T : Lp ℝ 2 ρ := u⁻¹ • Y
    have hT : AEStronglyMeasurable[J] T ρ :=
      (hYJ.const_smul u⁻¹).congr (Lp.coeFn_smul _ _).symm
    have ht : ∀ᵐ ω ∂ρ, |T ω| ≤ 1 := by
      filter_upwards [Lp.coeFn_smul u⁻¹ Y,hY] with ω hω hy
      rw [show T ω = _ from hω,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr hu.le),hy]
      exact (mul_le_mul_of_nonneg_left (show |g ω| ≤ u from by
        dsimp only [g]
        split_ifs with hw
        · exact hw
        · simpa only [abs_zero] using hu.le) (inv_nonneg.mpr hu.le)).trans_eq
        (inv_mul_cancel₀ hu.ne')
    have he : u • T = Y := by
      rw [show T = u⁻¹ • Y from rfl,smul_smul,mul_inv_cancel₀ hu.ne',one_smul]
    rw [← he,map_smul,smul_eq_mul,abs_mul,abs_of_pos hu,mul_comm u]
    exact mul_le_mul_of_nonneg_right (hbounded T hT ht) hu.le
  let v := lpNorm X p ρ
  have hv : 0 ≤ v := lpNorm_nonneg
  have hnorm : ‖Z‖^2 = ∫ ω, ‖k ω‖^2 ∂ρ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hZ] with ω hz
    rw [Real.inner_apply,hz,Real.norm_eq_abs,sq_abs,pow_two]
  have hvp : ∫ ω, ‖f ω‖^p ∂ρ = v ^ p := by
    have he : lpNorm f p ρ = v := by
      unfold v
      rw [← toReal_eLpNorm,← toReal_eLpNorm]
      exact congrArg ENNReal.toReal (eLpNorm_congr_ae hX.ae_eq_mk.symm)
    have hfa : AEStronglyMeasurable[mΩ] f ρ := hf.stronglyMeasurable.aestronglyMeasurable.mono hJ
    exact (norm_pow_integral (mΩ := mΩ) hfa (by omega : 0 < p)).symm.trans (congrArg (fun t : ℝ => t^p) he)
  have htail : ‖Z‖ ≤ u^(1-(p:ℝ)/2) * v ^ ((p:ℝ)/2) := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.rpow_nonneg hv _))).mp ?_
    have he : (u^(1-(p:ℝ)/2) * v ^ ((p:ℝ)/2))^2 = (u^(p-2))⁻¹ * v^p := by
      rw [mul_pow,← Real.rpow_mul_natCast hu.le,← Real.rpow_mul_natCast hv]
      have h₁ : (1-(p:ℝ)/2)*(↑(2:ℕ):ℝ) = -(↑(p-2:ℕ):ℝ) := by
        push_cast [Nat.cast_sub hp]
        ring
      have h₂ : ((p:ℝ)/2)*(↑(2:ℕ):ℝ) = p := by push_cast; ring
      rw [h₁,h₂,Real.rpow_neg hu.le,Real.rpow_natCast,Real.rpow_natCast]
    rw [he,hnorm,← hvp,← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      (hfₚ.integrable_norm_pow'.const_mul _) (.of_forall fun ω => ?_)
    by_cases hw : |f ω| ≤ u
    · simp only [k,g,ite_eq_left hw,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      positivity
    · simp only [k,g,ite_eq_right hw,sub_zero]
      have h := pow_le_pow_left₀ hu.le (le_of_lt (lt_of_not_ge hw)) (p-2)
      have heq : ‖f ω‖^p = ‖f ω‖^2 * ‖f ω‖^(p-2) := by rw [← pow_add,Nat.add_sub_cancel' hp]
      have h' : u^(p-2) * ‖f ω‖^2 ≤ ‖f ω‖^p := by
        rw [heq,mul_comm (‖f ω‖^2),Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
      rw [mul_comm ((u^(p-2))⁻¹),← div_eq_mul_inv,le_div_iff₀ (pow_pos hu _),mul_comm]
      exact h'
  change |L X| ≤ A*u + B*(u^(1-(p:ℝ)/2)*v^((p:ℝ)/2))
  rw [show L X = L (Y+Z) from congrArg L hXY,map_add]
  exact (abs_add_le ..).trans (add_le_add hsmall ((h₂ Z hZJ).trans (mul_le_mul_of_nonneg_left htail hB)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end

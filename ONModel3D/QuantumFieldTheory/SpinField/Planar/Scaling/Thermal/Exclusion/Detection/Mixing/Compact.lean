module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Resolution
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Diagonalize the positive compact physical heat operator. Every
radial vector then has a resolution at all dyadic scales, before
selecting a charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open Filter

open Selection.Threshold (Fiber level level_le_band)
open scoped InnerProductSpace

variable {P : Fiber}

/-- No restriction to the invariant space or to the magnetic sector. -/
structure RegularHeat (P : Fiber) : Prop where
  compact : IsCompactOperator P.heat
  positive : ∀ x, x ≠ 0 → 0 < ⟪x,P.heat x⟫_ℝ
  contraction : ∀ x, ‖P.heat x‖ ≤ ‖x‖

namespace RegularHeat

variable (h : RegularHeat P)
include h

theorem total [CompleteSpace P.E] :
    (⨆ e : ℝ, level P.heat e).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff]
  refine eq_bot_iff.mpr fun w hw => ?_
  have hzero : w ∈ (⨆ μ : ℝ, Module.End.eigenspace P.heat.toLinearMap μ)ᗮ := by
    rw [← Submodule.iInf_orthogonal]
    refine (Submodule.mem_iInf _).mpr fun μ z hz => ?_
    by_cases h₀ : z = 0
    · rw [h₀,inner_zero_left]
    have hp := h.positive z h₀
    have he : P.heat z = μ • z := Module.End.mem_eigenspace_iff.mp hz
    rw [he,real_inner_smul_right,real_inner_self_eq_norm_sq] at hp
    have hμ := pos_of_mul_pos_left hp (sq_nonneg _)
    apply hw z
    refine le_iSup (fun e => level P.heat e) (-Real.log μ) ?_
    rw [level,neg_neg,Real.exp_log hμ]
    exact hz
  rwa [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot h.compact P.symmetric]
    at hzero

theorem nonneg {e : ℝ} {x : P.E} (he : x ∈ level P.heat e) (hx : x ≠ 0) : 0 ≤ e := by
  have ht := h.contraction x
  have hh : P.heat x = Real.exp (-e) • x := Module.End.mem_eigenspace_iff.mp he
  rw [hh,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le] at ht
  have h' := le_of_mul_le_mul_right (ht.trans_eq (one_mul _).symm) (norm_pos_iff.mpr hx)
  exact neg_nonpos.mp (Real.exp_le_one_iff.mp h')

theorem resolve [CompleteSpace P.E] (x : P.E) :
    ∃ v : Resolution P, v.state 0 = x := by
  let F := level P.heat
  let : ∀ e, FiniteDimensional ℝ (F e) :=
    fun _ => Submodule.finiteDimensional_of_le (level_le_band (T := P.heat) le_rfl)
  have ho : OrthogonalFamily ℝ (fun e => F e) (fun e => (F e).subtypeₗᵢ) :=
    fun _ _ hij v w => distinct v.property w.property hij
  have hs := IsHilbertSum.mkInternal F ho h.total.ge
  obtain ⟨w,hw⟩ := hs.surjective_isometry x
  have hi : HasSum (fun e => (w e : P.E)) x := hw ▸ ho.hasSum_linearIsometry w
  have hp := (ho.summable_iff_norm_sq_summable w).mp hi.summable
  have ht (k : ℕ) : Summable (fun e => multiplier k e • (w e : P.E)) := by
    refine (ho.summable_iff_norm_sq_summable (fun e => multiplier k e • w e)).mpr ?_
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun e => ?_) hp
    by_cases h₀ : w e = 0
    · simp [h₀]
    have he := h.nonneg (w e).property (fun he => h₀ (Subtype.ext he))
    have hm : multiplier k e ≤ 1 := by
      simpa only [multiplier,neg_zero,Real.rpow_zero] using multiplier_mono k he
    rw [norm_smul,Real.norm_of_nonneg (multiplier_pos k e).le]
    exact pow_le_pow_left₀ (mul_nonneg (multiplier_pos k e).le (norm_nonneg _)) (mul_le_of_le_one_left (norm_nonneg _) hm) 2
  let v : Resolution P := ⟨fun e => w e,fun e => (w e).property,
    fun k => ∑' e, multiplier k e • (w e : P.E),fun k => (ht k).hasSum⟩
  refine ⟨v,(v.expansion 0).unique ?_⟩
  simpa only [v,multiplier,pow_zero,Real.one_rpow,one_smul] using hi

end RegularHeat

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

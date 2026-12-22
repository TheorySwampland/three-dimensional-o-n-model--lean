module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Finite.Power
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Finite.Far

/-! Marks and terminal sites may be restricted independently. Each
subset is measured against the same larger incoming row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative

open MeasureTheory Bridge Bridge.Arm Bridge.Occupation Weak
open StatisticalMechanics.PhaseDiagram XY
open scoped ENNReal
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (betaChi_pos)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site} {q : ↥Λ → ℝ}
    {D : Finset ↥Λ} {x y z : Site}

local notation "G" => freeGraph betaChi_pos.le Λ

open NearLeg (width width_pos)
open Long.Range (dyadicWeight self_le_dyadicWeight le_dyadicWeight)
open Qualification (amplitude amplitude_pos amplitude_antitone)

variable {T Y : Finset ↥Λ} {ρ M : ℝ} {i j : ℕ}

theorem width_anti (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) :
    Antitone (width ν ρ) := by
  intro i j hij
  rw [width,dyadicWeight]
  erw [Finset.sup'_le_iff]
  intro k hk
  have h₁ : (2:ℝ)^i ≤ 2^j := pow_le_pow_right₀ (by norm_num) hij
  have h₂ := amplitude_pos hν (2^k)
  rcases le_total k i with h|h
  · exact le_trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left
        (by positivity) (by positivity) h₁) hρ) h₂.le) (le_dyadicWeight _ _ h)
  have h₃ : (2:ℝ)^k ≤ 2^j := pow_le_pow_right₀ (by norm_num) (Finset.mem_Iic.mp hk)
  refine le_trans (mul_le_of_le_one_left h₂.le
    (Real.rpow_le_one (by positivity) ((div_le_one (by positivity)).mpr h₃) hρ)) ?_
  exact (amplitude_antitone hν (Nat.pow_le_pow_right (by decide) h)).trans
    (self_le_dyadicWeight _ _ i)

theorem duration_grow (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (i j : ℕ) :
    duration ν ρ (j+i) ≤ ((2:ℝ)^j)^3 * duration ν ρ i := by
  rw [duration,duration,pow_add,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (width_anti hν hρ (by omega : i ≤ j+i)) (by positivity)

theorem subset (hq : 0 ≤ q) (hu : q ≤ 1) (hM : 0 < M) (a : ↥Λ)
    (ht : T ⊆ D) (hy : Y ⊆ D) (k : ℕ) :
    ∑ b ∈ T, Marked.total G q a b (fun r => ENNReal.ofReal (Marked.unitTime Y M r ^ k)) ≤
      (∑ b ∈ D, Marked.total G q a b (fun r => ENNReal.ofReal (Marked.stay D r ^ k))) /
        ENNReal.ofReal (M^k) := by
  rw [div_eq_mul_inv,Finset.sum_mul]
  refine (Finset.sum_le_sum (s := T) (g := fun b => Marked.total G q a b
    (fun r => ENNReal.ofReal (Marked.stay D r ^ k)) * (ENNReal.ofReal (M^k))⁻¹) ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => zero_le))
  intro b _
  have hm : Measurable (fun r => ENNReal.ofReal (Marked.stay D r ^ k)) := by
    unfold Marked.stay; fun_prop
  rw [Marked.law_total _ _ _ _ ((Marked.measurable_unitTime Y M).pow_const k).ennreal_ofReal,
    Marked.law_total _ _ _ _ hm,← lintegral_mul_const _
      (show Measurable (fun h : History ↥Λ => ENNReal.ofReal (Marked.stay D (h 0)^k))
        from hm.comp (measurable_pi_apply 0))]
  apply lintegral_mono_ae
  filter_upwards [Marked.law_bound G a b hq] with h hh
  have hn (x : ↥Λ) : 0 ≤ 1-h 0 x := sub_nonneg.mpr ((hh.2.trans hu) x)
  have hs : Marked.stay Y (h 0) ≤ Marked.stay D (h 0) :=
    Finset.sum_le_sum_of_subset_of_nonneg hy (fun x _ _ => hn x)
  rw [Marked.unitTime,div_pow,ENNReal.ofReal_div_of_pos (pow_pos hM _),div_eq_mul_inv]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => hn x) hs k)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
end

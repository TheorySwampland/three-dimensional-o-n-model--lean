module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Lune.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Test
import Mathlib.Tactic.Linarith

/-! Transport the measurable curvature price back to the patch.
The test contributes its supremum once for each of the four endpoints. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Lune

open Set Filter MeasureTheory Real
open Loop (patch Weight)

variable {β : ℝ → ℝ} {η : ℝ × ℝ → ℝ} {ε K C : ℝ}

theorem weighted (hw : Weight η) (hs : tsupport η ⊆ patch)
    (hk : 0 < K) (hK : ∀ z, |η z| ≤ K)
    (hm : Measurable β) (hi : Integrable β) (hn : ∀ u, 0 ≤ β u) (hb : (∫ u, β u) ≤ C) (i : Bool) :
    Integrable (fun z => η z * β (reading i z)) ∧
    (∫ z, η z * β (reading i z)) ≤ K * C := by
  have hu : IntegrableOn (β ∘ reading i) patch :=
    (hi.mono_measure (reading_map i)).comp_aemeasurable (measurable_reading i).aemeasurable
  have ha := hu.integrable_indicator patch_measurable
  have hmaj (z) : ‖η z * β (reading i z)‖ ≤ K * patch.indicator (β ∘ reading i) z := by
    by_cases hz : z ∈ patch
    · rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (hn _),indicator_of_mem hz]
      exact mul_le_mul_of_nonneg_right (hK z) (hn _)
    rw [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport η from fun h => hz (hs h)),
      indicator_of_notMem hz,zero_mul,mul_zero,norm_zero]
  have ht : Integrable (fun z => η z * β (reading i z)) := by
    refine (ha.const_mul K).mono' ?_ (.of_forall hmaj)
    exact (hw.smooth.continuous.measurable.mul (hm.comp (measurable_reading i))).aestronglyMeasurable
  refine ⟨ht,(integral_mono ht (ha.const_mul K)
    (fun z => (le_abs_self _).trans (hmaj z))).trans ?_⟩
  rw [integral_const_mul,integral_indicator patch_measurable]
  apply mul_le_mul_of_nonneg_left _ hk.le
  have he := integral_mono_measure (reading_map i) (.of_forall hn) hi
  rw [integral_map (measurable_reading i).aemeasurable
    (hi.mono_measure (reading_map i)).aestronglyMeasurable] at he
  exact he.trans hb

theorem total_bill (hw : Weight η) (hs : tsupport η ⊆ patch)
    (hk : 0 < K) (hK : ∀ z, |η z| ≤ K)
    (hm : Measurable β) (hi : Integrable β) (hn : ∀ u, 0 ≤ β u) (hb : (∫ u, β u) ≤ C) (ε : ℝ) :
    Integrable (fun z => η z * bill ε β z) ∧
    (∫ z, η z * bill ε β z) ≤ 3*ε + 4*K*C := by
  have hp (i : End) := weighted hw hs hk hK hm hi hn hb i.1
  have hd : Integrable (fun z => η z * (3*ε)) :=
    (hw.smooth.continuous.integrable_of_hasCompactSupport hw.compact).mul_const (3*ε)
  have ht := integrable_finsetSum Finset.univ (fun i _ => (hp i).1)
  simp only [bill,mul_add,Finset.mul_sum]
  refine ⟨hd.add ht,?_⟩
  rw [integral_add hd ht,integral_mul_const,hw.mass,one_mul,
    integral_finsetSum _ (fun i _ => (hp i).1)]
  apply add_le_add le_rfl
  refine le_trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hp i).2)) ?_
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card End = 4 by decide,nsmul_eq_mul]
  norm_num [mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Lune
end

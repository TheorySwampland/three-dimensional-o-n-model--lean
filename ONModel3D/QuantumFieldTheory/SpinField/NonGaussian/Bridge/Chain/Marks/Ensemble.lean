module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Count
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Exit

/-! The endpoint measure of the ordered chains includes the final vacuum partition and is normalized by the original partition. Its total mass is the prescribed pairing mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks

open MeasureTheory Filter Set
open scoped ENNReal Topology
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J]
  {b c : Kernel I} {F H : Reading I} {q r u : I → ℝ} {v : J → I → ℝ≥0∞}
  {S T : Finset J} {k n j : ℕ}

variable {E : Type} [Fintype E] {g : Graph I E} {w : I → ℝ}

def ensemble (g : Graph I E) (w : I → ℝ) (k : ℕ) :=
  (Z g 1)⁻¹ • (law (mix g w w) k 1).withDensity (Z g)

theorem lintegral_ensemble (g : Graph I E) (w : I → ℝ) (k : ℕ) (hf : Measurable F) :
    (∫⁻ r, F r ∂ensemble g w k) = iterate (mix g w w) k (Z g * F) 1 / Z g 1 := by
  rw [ensemble,lintegral_smul_measure,smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_Z g) hf,
    law_integral _ _ _ ((measurable_Z _).mul hf),div_eq_mul_inv,mul_comm]

theorem ensemble_mass (g : Graph I E) (hw : 0 ≤ w) (k : ℕ) :
    ensemble g w k univ = ENNReal.ofReal (family g w k 1) := by
  have he := lintegral_ensemble g w k (F := 1) measurable_const
  simpa only [Pi.one_apply,lintegral_one,mul_one,iterate_div g hw k zero_le_one le_rfl]
    using he

theorem ensemble_finite (g : Graph I E) (hw : 0 ≤ w) (k : ℕ) :
    IsFiniteMeasure (ensemble g w k) :=
  ⟨by rw [ensemble_mass g hw];exact ENNReal.ofReal_lt_top⟩

theorem ensemble_bound (g : Graph I E) (w : I → ℝ) (k : ℕ) :
    ∀ᵐ r ∂ensemble g w k, r ∈ Icc (0 : I → ℝ) 1 := by
  rw [ae_iff]
  let S := (Icc (0 : I → ℝ) 1)ᶜ
  have hs : MeasurableSet S := measurableSet_Icc.compl
  change ensemble g w k S = 0
  rw [← setLIntegral_one,← lintegral_indicator hs,
    lintegral_ensemble _ _ _ (measurable_const.indicator hs)]
  have hh : iterate (mix g w w) k (Z g * S.indicator (fun _ => 1)) 1 =
      iterate (mix g w w) k (fun _ => 0) 1 :=
    iterate_congr _ _ zero_le_one fun r hr hu => by
      rw [Pi.mul_apply,indicator_of_notMem (show r ∉ S from fun hn => hn ⟨hr,hu⟩),mul_zero]
  rw [hh,← law_integral _ _ _ measurable_const,lintegral_zero,ENNReal.zero_div]

theorem ensemble_integrable (g : Graph I E) (hw : 0 ≤ w) (k : ℕ)
    {f : (I → ℝ) → ℝ} (hf : Continuous f) : Integrable f (ensemble g w k) := by
  have hi := ensemble_finite g hw k
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:I → ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable B
    ((ensemble_bound g w k).mono fun r hr => hB r hr)

theorem family_le (g : Graph I E) (hw : 0 ≤ w) (k : ℕ) (hq : 0 ≤ q) (hu : q ≤ 1) :
    family g w k q ≤ (variance g w 1)^k := by
  have he := capped _ (measurable_Z g) k (mix_cap g hw) hq hu
  have hv := variance_nonneg g hw 1
  rw [iterate_eq g hw k hq hu,mul_comm (Z g q),ENNReal.mul_le_mul_iff_left
    (Z_pos g q).ne' (Z_top g q),← ENNReal.ofReal_pow hv] at he
  exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hv _)).mp he

theorem family_real (g : Graph I E) (hw : 0 ≤ w) (k : ℕ) :
    (ensemble g w k).real univ = family g w k 1 := by
  rw [Measure.real,ensemble_mass g hw,ENNReal.toReal_ofReal (family_nonneg g hw ..)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks
end

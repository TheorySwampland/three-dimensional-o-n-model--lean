module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Boundary
import ONModel3D.StatisticalMechanics.FiniteDLR

/-! Lowering the temperature parameter on the incident bonds implements
the homogeneous specification inside the box. Exterior spins are averaged
with their actual reweighted law. No assumption on pinned limits is made. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {T : ℕ → ℝ} {M R : ℕ} {t β : ℝ} {Λ Ω : Finset Site} {x y : Site}

private theorem weight_change (b d : ℝ) (Λ : Finset Site)
    (σ : SpinConfiguration 2) (η : Pattern 2 Λ) :
    bondTilt 2 (incidentBonds Λ) (fun _ => d) (fillRegion Λ σ η) *
      weight b Λ (fun z => (σ z).val) η =
        weight (b - d) Λ (fun z => (σ z).val) η := by
  simp only [weight_fill,bondTilt_apply,← Finset.mul_sum,bondValue_apply,target,
    ← Real.exp_add,sub_eq_neg_add,add_mul,neg_mul]

/-- Resampling the whole tilted box at the new homogeneous coupling
preserves every continuous observable, including exterior tests. -/
theorem resample_table (hν : IsFreeBoundaryState betaChi ν) (T : ℕ → ℝ)
    (M R : ℕ) (t : ℝ) (F : C(SpinConfiguration 2, ℝ)) :
    (∫ σ, F σ ∂(table ν T M R t).toMeasure) =
      ∫ σ, resample (temperature betaChi T R t) (box (M*R)) F σ
        ∂(table ν T M R t).toMeasure := by
  let Λ := box (M*R)
  let B := bondTilt 2 (incidentBonds Λ) (fun _ => t / T R)
  let β := temperature betaChi T R t
  let G : C(SpinConfiguration 2,ℝ) := ⟨_,continuous_resample β Λ F⟩
  have hz (σ : SpinConfiguration 2) : resample betaChi Λ ((F - G) * B) σ = 0 := by
    change (∫ η, ((F (fillRegion Λ σ η) - resample β Λ F (fillRegion Λ σ η)) *
      B (fillRegion Λ σ η)) * weight betaChi Λ (fun z => (σ z).val) η ∂reference 2 Λ) /
      (∫ η, weight betaChi Λ (fun z => (σ z).val) η ∂reference 2 Λ) = 0
    simp_rw [B, mul_assoc, weight_change]
    simp only [β, temperature, integral_centered, zero_div]
  have he : (∫ σ, (F σ - G σ) * B σ ∂ν.toMeasure) = 0 := by
    have h := gibbs_reading (NonGaussian.Threshold.state_of_free hν).gibbs Λ ((F-G)*B)
    simp only [readings,integral_updateLaw,hz,integral_zero] at h
    exact h
  change _ = ∫ σ, G σ ∂(table ν T M R t).toMeasure
  rw [table_eq,table_eq]
  simp_rw [sub_mul] at he
  rw [integral_sub ((F.continuous.fun_mul B.continuous).integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((G.continuous.fun_mul B.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _))] at he
  exact congrArg (· / (∫ σ, B σ ∂ν.toMeasure)) (sub_eq_zero.mp he)

theorem pair_table_le_plus (hν : IsFreeBoundaryState betaChi ν)
    (hβ : 0 ≤ temperature betaChi T R t)
    (hx : x ∈ box (M*R)) (hy : y ∈ box (M*R)) :
    pair (table ν T M R t) x y ≤ pair (XY.plusLaw (temperature betaChi T R t) (box (M*R))) x y := by
  let Λ := box (M*R)
  let a : ↥Λ := ⟨x,hx⟩
  let b : ↥Λ := ⟨y,hy⟩
  let p := XY.evaluation a / XY.evaluation b
  let β := temperature betaChi T R t
  let F := observe (XY.chargeTest p 1)
  rw [pair_charge _ a b, pair_charge _ a b, readings, readings, XY.plusLaw, integral_updateLaw,
    resample_table hν]
  have h := integral_mono (μ := (table ν T M R t).toMeasure)
    ((continuous_resample β Λ F).integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_const (resample β Λ F XY.aligned))
    (XY.resample_charge_le hβ le_rfl (Finset.Subset.refl Λ) p 1)
  simpa only [integral_const,probReal_univ,one_smul] using h

/-- Monotonicity for a single aligned boundary observation. -/
theorem arm_antitone (hβ : 0 ≤ β) (h : Λ ⊆ Ω) (hx : x ∈ Λ) :
    arm β Ω x ≤ arm β Λ x := by
  let a : ↥Λ := ⟨x,hx⟩
  let F := observe (XY.chargeTest (XY.evaluation a) 1)
  have he : arm β Ω x = ∫ σ, F σ ∂(XY.plusLaw β Ω).toMeasure := by
    apply integral_congr_ae
    filter_upwards with σ
    change ⟪(σ x).val, XY.axis.val⟫_ℝ = XY.re (XY.point (σ x) * 1)
    rw [XY.inner_eq,XY.point_axis,div_one,mul_one]
  rw [he,arm_charge β a,readings]
  change _ ≤ ∫ σ, F σ ∂(updateLaw β Λ XY.aligned).toMeasure
  rw [integral_updateLaw]
  have hu := integral_resample_of_boundary β h (fun z => (XY.aligned z).val)
    XY.aligned (fun _ _ _ => rfl) F
  rw [XY.plusLaw, updateLaw,hu]
  have hi := integral_mono (μ := (XY.plusLaw β Ω).toMeasure)
    ((continuous_resample β Λ F).integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_const (resample β Λ F XY.aligned))
    (XY.resample_charge_le hβ le_rfl (Finset.Subset.refl Λ) (XY.evaluation a) 1)
  simpa only [integral_const,probReal_univ,one_smul] using! hi

theorem arm_translate (β : ℝ) (Λ : Finset Site) (x : Site) :
    arm β (move x Λ) x = arm β Λ 0 := by
  let F : C(SpinConfiguration 2,ℝ) :=
    ⟨fun σ => ⟪(σ 0).val, XY.axis.val⟫_ℝ, (continuous_spin 2 0).inner continuous_const⟩
  have h := resample_shift β x Λ F XY.aligned
  change resample β Λ F XY.aligned = _ at h
  rw [← integral_updateLaw,← integral_updateLaw] at h
  simpa only [F,ContinuousMap.comp_apply,ContinuousMap.coe_mk,shift,add_zero] using! h.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose

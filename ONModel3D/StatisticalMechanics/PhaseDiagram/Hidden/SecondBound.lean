module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.ShiftAngle
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.SignBound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Zonal
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Circle.AlignedUpdate

/-! The second real harmonic after a rotation by π/4, as in the
one-site comparison of continuity/mirror.md, lines 18–25 and 35–39.
The rotated cross term is half the original harmonic. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical
open Activation (Record)
open Charge (coord continuous_coord discRadius_nonneg)
open Amplitude (alignedExterior alignedUpdate circleLaw inside regenerate updateSample
  continuous_updateSample integral_circleLaw continuous_coordinate continuous_aligned_regenerate
  integral_alignedUpdate)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {D : Finset Site} {x : Site}

private theorem diagonal_phase : ∃ a : Circle, 0 ≤ (a : ℂ).re ∧
    (∀ z : ℂ, 2 * (((a : ℂ) * z).re * ((a : ℂ) * z).im) = (z^2).re) ∧
    ∀ z : ℂ, 2 * ((a : ℂ) * z).re = Real.sqrt 2 * (z.re - z.im) := by
  let a := Circle.exp (Real.pi / 4)
  have hr : (a : ℂ).re = Real.sqrt 2 / 2 := by
    simp [a,Circle.coe_exp,Complex.exp_re,Real.cos_pi_div_four]
  have hi : (a : ℂ).im = Real.sqrt 2 / 2 := by
    simp [a,Circle.coe_exp,Complex.exp_im,Real.sin_pi_div_four]
  refine ⟨a,by rw [hr]; positivity,fun z => ?_,fun z => ?_⟩
  · rw [Complex.mul_re,Complex.mul_im,hr,hi]
    calc
      _ = (Real.sqrt 2)^2 / 2 * (z.re * z.re - z.im * z.im) := by ring
      _ = _ := by rw [Real.sq_sqrt (by norm_num),sq,Complex.mul_re]; ring
  · rw [Complex.mul_re,hr,hi]
    ring

theorem regenerate_second_le (hij : i ≠ j) (hβ : 0 ≤ β) (U : Record i j) (hx : x ∈ D) :
    regenerate hij β D U (alignedExterior hij U) (fun σ => Length.harmonic i j 2 (σ x).val) ≤
      Real.sqrt 2 * regenerate hij β D U (alignedExterior hij U) (fun σ => (σ x).val i) := by
  obtain ⟨a,ha,hcross,hfirst⟩ := diagonal_phase
  have hout (y : Site) (_ : y ∉ D) : 0 ≤ (exterior hij U a y).val i := by
    rw [first_exterior]
    exact mul_nonneg (discRadius_nonneg _) ha
  have hc : regenerate hij β D U (exterior hij U a)
      (fun σ => (coord i j (σ x)).re * (coord i j (σ x)).im) ≤
      regenerate hij β D U (exterior hij U a) (fun σ => (coord i j (σ x)).re) := by
    simpa [coord] using (le_abs_self _).trans
      (regenerate_cross_le hij hβ hx _ hout (pr_exterior hij U a))
  rw [regenerate_exterior hij β U a hx (fun z => z.re * z.im),
    regenerate_exterior hij β U a hx Complex.re] at hc
  have hzero := regenerate_aligned_im hij β U hx
  simp only [regenerate,← integral_circleLaw] at hc hzero ⊢
  have h := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ 2 by norm_num)
  rw [← integral_const_mul,← integral_const_mul] at h
  simp_rw [hcross,hfirst] at h
  let Z (z : ↥D → Circle) :=
    coord i j (updateSample hij (alignedExterior hij U) (inside D U) z x)
  have hZ : Continuous Z := (continuous_coord i j).comp ((continuous_apply x).comp
    (continuous_updateSample hij (alignedExterior hij U) (inside D U)))
  have hr : Integrable (fun z => (Z z).re)
      (circleLaw hij β (alignedExterior hij U) (inside D U)).toMeasure :=
    (Complex.continuous_re.comp hZ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi : Integrable (fun z => (Z z).im)
      (circleLaw hij β (alignedExterior hij U) (inside D U)).toMeasure :=
    (Complex.continuous_im.comp hZ).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_const_mul,integral_sub hr hi,hzero,sub_zero] at h
  simpa [coord,Length.harmonic,Z] using h

theorem alignedUpdate_second_le (hij : i ≠ j) (hβ : 0 ≤ β)
    (μ : ProbabilityMeasure (SpinConfiguration N)) (D : Finset Site) (hx : (0 : Site) ∈ D) :
    let ν := alignedUpdate hij β D μ
    (∫ σ, Length.harmonic i j 2 (σ 0).val ∂ν.toMeasure) ≤ Real.sqrt 2 * magnetization ν i := by
  have hf : Continuous (fun σ : SpinConfiguration N => Length.harmonic i j 2 (σ 0).val) :=
    (Length.continuous_harmonic i j 2).comp (continuous_spin N 0)
  have hg : Continuous (fun σ : SpinConfiguration N => (σ 0).val i) :=
    (continuous_apply 0).comp (continuous_coordinate i)
  dsimp only
  rw [magnetization_apply,integral_alignedUpdate hij β D μ hf,
    integral_alignedUpdate hij β D μ hg,← integral_const_mul]
  exact integral_mono
    ((continuous_aligned_regenerate hij β D hf).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    (((continuous_aligned_regenerate hij β D hg).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _) (fun σ => regenerate_second_le hij hβ _ hx)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden

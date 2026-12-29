module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Row
public import MaximalCorrelation.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReflectShift
import MaximalCorrelation.Covariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The Gibbs row bounds a product of observables on opposite sides of
the time plane by two reflected squares. The real test on the negative
side can also be bounded by its ordinary second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice

open MeasureTheory StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (axisReflection sq_le_of_quadratic Normal)
open scoped ComplexConjugate

local notation "Ω" => SpinConfiguration 2
local notation "θ" => axisReflection 0 0

private def reflect (σ : Ω) : Ω := σ ∘ θ

private theorem reflect_involutive : Function.Involutive reflect := by
  have h : Function.Involutive θ := by
    rw [← Normal.axis_mirror]
    exact (Normal.axis 0).mirror_involutive 0
  intro σ
  funext x
  exact congrArg σ (h x)

private theorem continuous_reflect : Continuous reflect :=
  continuous_pi fun x => continuous_apply (θ x)

private theorem integral_reflect (b : Length.Band) {F : Ω → ℝ} (hF : Continuous F) :
    (∫ σ, F (reflect σ) ∂(XY.freeState b).toMeasure) = ∫ σ, F σ ∂(XY.freeState b).toMeasure := by
  have hr := (Length.input b).reflected
  have hp := Critical.HasCubicSymmetry.axis (ν := XY.freeState b) hr.cubic hr.stationary 0 0
  have h := integral_map hp.aemeasurable hF.aestronglyMeasurable
  rw [hp.map_eq] at h
  exact h.symm

private theorem int (b : Length.Band) {F : Ω → ℝ} (hF : Continuous F) :
    Integrable F (XY.freeState b).toMeasure :=
  hF.integrable_of_hasCompactSupport (.of_compactSpace _)

variable (b : Length.Band) {T A : Finset Site} {W : Ω → ℝ}

private theorem diagonal_nonneg {Z : Ω → ℝ} (hA : ∀ x ∈ A, 0 < x 0)
    (hZ : Continuous Z) (hZs : DependsOn Z (A : Set Site)) :
    0 ≤ ∫ σ, Z σ * Z (σ ∘ θ) ∂(XY.freeState b).toMeasure :=
  (Length.input b).reflected.axis 0 0 _ A.finite_toSet
    (fun x hx => mul_nonneg (by decide) (hA x hx).le) Z
    ⟨hZ.measurable,hZ.memLp_of_hasCompactSupport (.of_compactSpace _),hZs⟩

theorem schwarz_form {Z : Ω → ℝ} (hT : ∀ x ∈ T, x 0 < 0) (hA : ∀ x ∈ A, 0 < x 0)
    (hW : Continuous W) (hZ : Continuous Z)
    (hWs : DependsOn W (T : Set Site)) (hZs : DependsOn Z (A : Set Site)) :
    |∫ σ, W σ * Z σ ∂(XY.freeState b).toMeasure|^2 ≤
      (∫ σ, W σ * W (σ ∘ θ) ∂(XY.freeState b).toMeasure) *
        (∫ σ, Z (σ ∘ θ) * Z σ ∂(XY.freeState b).toMeasure) := by
  rw [sq_abs]
  simp only [mul_comm (Z (_ ∘ θ))]
  apply sq_le_of_quadratic
  intro t
  let X := W ∘ reflect
  let B := T.image θ ∪ A
  have hX : Continuous X := hW.comp continuous_reflect
  have hR : Continuous (Z ∘ reflect) := hZ.comp continuous_reflect
  have hB : (B : Set Site) ⊆ {x | (0 : ℤ) ≤ 2 * x 0} := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      change 0 ≤ 2 * θ y 0
      simpa [axisReflection] using mul_nonneg (by decide : (0:ℤ) ≤ 2)
        (neg_nonneg.mpr (hT y hy).le)
    · exact mul_nonneg (by decide) (hA x hx).le
  let F (σ : Ω) := t * X σ + Z σ
  have hF : Continuous F := (hX.const_mul t).add hZ
  have hFs : DependsOn F (B : Set Site) := by
    intro σ τ he
    have hx : X σ = X τ := hWs fun x hx => he (θ x)
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩))
    have hz : Z σ = Z τ := hZs fun x hx => he x (Finset.mem_union_right _ hx)
    dsimp only [F]
    rw [hx,hz]
  have hn := (Length.input b).reflected.axis 0 0 _ B.finite_toSet hB F
    ⟨hF.measurable,hF.memLp_of_hasCompactSupport (.of_compactSpace _),hFs⟩
  have he (σ : Ω) : F σ * F (σ ∘ θ) =
      t^2 * (W σ * X σ) + t * (X σ * Z (reflect σ)) +
        t * (W σ * Z σ) + Z σ * Z (reflect σ) := by
    change (t * X σ + Z σ) * (t * W (reflect (reflect σ)) + Z (reflect σ)) = _
    rw [reflect_involutive σ]
    ring
  let μ := (XY.freeState b).toMeasure
  have h₁ : Integrable (fun σ => t^2 * (W σ * X σ)) μ :=
    int b ((hW.mul hX).const_mul (t^2))
  have h₂ : Integrable (fun σ => t * (X σ * Z (reflect σ))) μ :=
    int b ((hX.mul hR).const_mul t)
  have h₃ : Integrable (fun σ => t * (W σ * Z σ)) μ := int b ((hW.mul hZ).const_mul t)
  have h₄ : Integrable (fun σ => Z σ * Z (reflect σ)) μ := int b (hZ.mul hR)
  have hc : (∫ σ, X σ * Z (reflect σ) ∂μ) = ∫ σ, W σ * Z σ ∂μ :=
    integral_reflect b (hW.mul hZ)
  simp_rw [he] at hn
  erw [integral_add ((h₁.add h₂).add h₃) h₄,integral_add (h₁.add h₂) h₃,
    integral_add h₁ h₂,integral_const_mul,integral_const_mul,integral_const_mul,hc] at hn
  change 0 ≤ (∫ σ, W σ * X σ ∂μ) * (t*t) +
    (2 * ∫ σ, W σ * Z σ ∂μ) * t + ∫ σ, Z σ * Z (reflect σ) ∂μ
  nlinarith only [hn]

private theorem reflected_le_second (hW : Continuous W) :
    (∫ σ, W σ * W (σ ∘ θ) ∂(XY.freeState b).toMeasure) ≤ ∫ σ, W σ^2 ∂(XY.freeState b).toMeasure := by
  have hX : Continuous (W ∘ reflect) := hW.comp continuous_reflect
  have h₁ : Integrable (fun σ => W σ^2) (XY.freeState b).toMeasure := int b (hW.pow 2)
  have h₂ : Integrable (fun σ => W (reflect σ)^2) (XY.freeState b).toMeasure := int b (hX.pow 2)
  calc
    _ ≤ ∫ σ, (W σ^2 + W (reflect σ)^2) / 2 ∂(XY.freeState b).toMeasure := by
      refine integral_mono (int b (hW.mul hX))
        (int b (((hW.pow 2).add (hX.pow 2)).div_const 2)) fun σ => ?_
      change W σ * W (reflect σ) ≤ _
      nlinarith only [sq_nonneg (W σ - W (reflect σ))]
    _ = _ := by
      have he : (∫ σ, W (reflect σ)^2 ∂(XY.freeState b).toMeasure) =
          ∫ σ, W σ^2 ∂(XY.freeState b).toMeasure := integral_reflect b (hW.pow 2)
      rw [integral_div,integral_add h₁ h₂,he]
      ring

theorem schwarz {Z : Ω → ℝ} (hT : ∀ x ∈ T, x 0 < 0) (hA : ∀ x ∈ A, 0 < x 0)
    (hW : Continuous W) (hZ : Continuous Z)
    (hWs : DependsOn W (T : Set Site)) (hZs : DependsOn Z (A : Set Site)) :
    |∫ σ, W σ * Z σ ∂(XY.freeState b).toMeasure|^2 ≤
      (∫ σ, W σ^2 ∂(XY.freeState b).toMeasure) *
        (∫ σ, Z (σ ∘ θ) * Z σ ∂(XY.freeState b).toMeasure) := by
  have hZ₀ : 0 ≤ ∫ σ, Z (σ ∘ θ) * Z σ ∂(XY.freeState b).toMeasure := by
    simpa only [mul_comm] using diagonal_nonneg b hA hZ hZs
  exact (schwarz_form b hT hA hW hZ hWs hZs).trans
    (mul_le_mul_of_nonneg_right (reflected_le_second b hW) hZ₀)

private theorem complex_of_real {Z : Ω → ℂ} {P : ℝ}
    (hW : Continuous W) (hZ : Continuous Z) (hZs : DependsOn Z (A : Set Site))
    (h : ∀ F : Ω → ℝ, Continuous F → DependsOn F (A : Set Site) →
      |∫ σ, W σ * F σ ∂(XY.freeState b).toMeasure|^2 ≤
        P * (∫ σ, F (σ ∘ θ) * F σ ∂(XY.freeState b).toMeasure)) :
    ‖∫ σ, (W σ : ℂ) * Z σ ∂(XY.freeState b).toMeasure‖^2 ≤
      P * (∫ σ, conj (Z (σ ∘ θ)) * Z σ ∂(XY.freeState b).toMeasure).re := by
  have hg : Integrable (fun σ => (W σ : ℂ) * Z σ) (XY.freeState b).toMeasure :=
    ((Complex.continuous_ofReal.comp hW).mul hZ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hr : (∫ σ, (W σ : ℂ) * Z σ ∂(XY.freeState b).toMeasure).re =
      ∫ σ, W σ * (Z σ).re ∂(XY.freeState b).toMeasure := by
    change RCLike.re (∫ σ, (W σ : ℂ) * Z σ ∂(XY.freeState b).toMeasure) = _
    rw [← integral_re hg]
    exact integral_congr_ae (ae_of_all _ fun σ => Complex.re_ofReal_mul _ _)
  have hi : (∫ σ, (W σ : ℂ) * Z σ ∂(XY.freeState b).toMeasure).im =
      ∫ σ, W σ * (Z σ).im ∂(XY.freeState b).toMeasure := by
    change RCLike.im (∫ σ, (W σ : ℂ) * Z σ ∂(XY.freeState b).toMeasure) = _
    rw [← integral_im hg]
    exact integral_congr_ae (ae_of_all _ fun σ => Complex.im_ofReal_mul _ _)
  let R := Complex.re ∘ Z
  let I := Complex.im ∘ Z
  have hR : Continuous R := Complex.continuous_re.comp hZ
  have hI : Continuous I := Complex.continuous_im.comp hZ
  have hc : (∫ σ, conj (Z (σ ∘ θ)) * Z σ ∂(XY.freeState b).toMeasure).re =
      (∫ σ, R (reflect σ) * R σ ∂(XY.freeState b).toMeasure) +
        ∫ σ, I (reflect σ) * I σ ∂(XY.freeState b).toMeasure := by
    have hG : Continuous (fun σ => conj (Z (σ ∘ θ)) * Z σ) :=
      (Complex.continuous_conj.comp (hZ.comp continuous_reflect)).mul hZ
    have hm : Integrable (fun σ => conj (Z (σ ∘ θ)) * Z σ) (XY.freeState b).toMeasure :=
      hG.integrable_of_hasCompactSupport (.of_compactSpace _)
    have h₁ : Integrable (fun σ => R (reflect σ) * R σ) (XY.freeState b).toMeasure :=
      int b ((hR.comp continuous_reflect).mul hR)
    have h₂ : Integrable (fun σ => I (reflect σ) * I σ) (XY.freeState b).toMeasure :=
      int b ((hI.comp continuous_reflect).mul hI)
    change RCLike.re (∫ σ, conj (Z (σ ∘ θ)) * Z σ ∂(XY.freeState b).toMeasure) = _
    rw [← integral_re hm,← integral_add h₁ h₂]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    change (conj (Z (reflect σ)) * Z σ).re = _
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add,R,I,
      Function.comp_apply]
  rw [Complex.sq_norm,Complex.normSq_apply,hr,hi,hc,mul_add]
  have hs := add_le_add (h R hR (fun _ _ he => congrArg Complex.re (hZs he)))
    (h I hI (fun _ _ he => congrArg Complex.im (hZs he)))
  simp only [sq_abs] at hs
  simpa only [pow_two,R,I,reflect,Function.comp_apply] using hs

theorem schwarz_form_complex {Z : Ω → ℂ} (hT : ∀ x ∈ T, x 0 < 0) (hA : ∀ x ∈ A, 0 < x 0)
    (hW : Continuous W) (hZ : Continuous Z)
    (hWs : DependsOn W (T : Set Site)) (hZs : DependsOn Z (A : Set Site)) :
    ‖∫ σ, (W σ : ℂ) * Z σ ∂(XY.freeState b).toMeasure‖^2 ≤
      (∫ σ, W σ * W (σ ∘ θ) ∂(XY.freeState b).toMeasure) *
        (∫ σ, conj (Z (σ ∘ θ)) * Z σ ∂(XY.freeState b).toMeasure).re :=
  complex_of_real b hW hZ hZs fun _ hf hs => schwarz_form b hT hA hW hf hWs hs

theorem schwarz_complex {Z : Ω → ℂ} (hT : ∀ x ∈ T, x 0 < 0) (hA : ∀ x ∈ A, 0 < x 0)
    (hW : Continuous W) (hZ : Continuous Z)
    (hWs : DependsOn W (T : Set Site)) (hZs : DependsOn Z (A : Set Site)) :
    ‖∫ σ, (W σ : ℂ) * Z σ ∂(XY.freeState b).toMeasure‖^2 ≤
      (∫ σ, W σ^2 ∂(XY.freeState b).toMeasure) *
        (∫ σ, conj (Z (σ ∘ θ)) * Z σ ∂(XY.freeState b).toMeasure).re :=
  complex_of_real b hW hZ hZs fun _ hf hs => schwarz b hT hA hW hf hWs hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Smoothing.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair

/-! Seventh-order approximation in L² for a product of two magnetic
coordinates. Both windows may depend on the same spin configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Smoothing

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open ContactGrid QFTInfra.CFT
open Critical.Interaction hiding radius
open NonGaussian
open OrderedPhase.Wick (abs_integral_mul_le_sqrt)


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {b : Spacing} {f g : RealTest}

variable {X Y U V : Observable} {A B t : ℝ}

private theorem square_product (hX : Continuous X) (hY : Continuous Y)
    (ha : (∫ σ, X σ ^ 4 ∂ν.toMeasure) ≤ t ^ 4 * A)
    (hb : (∫ σ, Y σ ^ 4 ∂ν.toMeasure) ≤ B) :
    (∫ σ, (X σ * Y σ) ^ 2 ∂ν.toMeasure) ≤ t ^ 2 * (Real.sqrt A * Real.sqrt B) := by
  have hi {Z : Observable} (hZ : Continuous Z) :
      Integrable (fun σ => (Z σ ^ 2) ^ 2) ν.toMeasure :=
    ((hZ.pow 2).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h := abs_integral_mul_le_sqrt (f := fun σ => X σ ^ 2)
    (g := fun σ => Y σ ^ 2) (hi hX) (hi hY)
  simp only [← pow_mul, show 2 * 2 = 4 from rfl] at h
  simp only [mul_pow]
  refine (le_abs_self _).trans (h.trans ((mul_le_mul (Real.sqrt_le_sqrt ha)
    (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_))
  rw [Real.sqrt_mul (by positivity), show t ^ 4 = (t ^ 2) ^ 2 from (pow_mul t 2 2),
    Real.sqrt_sq (sq_nonneg _), mul_assoc]

private theorem square_difference (hX : Continuous X) (hY : Continuous Y)
    (hU : Continuous U) (hV : Continuous V)
    (hx : (∫ σ, X σ ^ 4 ∂ν.toMeasure) ≤ A) (hv : (∫ σ, V σ ^ 4 ∂ν.toMeasure) ≤ B)
    (ha : (∫ σ, (U σ - X σ) ^ 4 ∂ν.toMeasure) ≤ t ^ 4 * A)
    (hb : (∫ σ, (V σ - Y σ) ^ 4 ∂ν.toMeasure) ≤ t ^ 4 * B) :
    (∫ σ, (U σ * V σ - X σ * Y σ) ^ 2 ∂ν.toMeasure) ≤
      (4 * (Real.sqrt A * Real.sqrt B)) * t ^ 2 := by
  let p := fun σ => ((U σ - X σ) * V σ) ^ 2
  let q := fun σ => ((V σ - Y σ) * X σ) ^ 2
  have hi : Integrable (fun σ => (U σ * V σ - X σ * Y σ) ^ 2) ν.toMeasure :=
    (((hU.mul hV).sub (hX.mul hY)).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hp : Integrable p ν.toMeasure :=
    (((hU.sub hX).mul hV).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hq : Integrable q ν.toMeasure :=
    (((hV.sub hY).mul hX).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_mono hi ((hp.add hq).const_mul 2) (fun σ => ?_)).trans ?_
  · simp only [p, q, Pi.add_apply]
    nlinarith only [sq_nonneg ((U σ - X σ) * V σ - (V σ - Y σ) * X σ)]
  · simp only [Pi.add_apply, integral_const_mul, integral_add hp hq]
    have h₁ := square_product (hU.sub hX) hV ha hv
    have h₂ := square_product (hV.sub hY) hX hb hx
    unfold p q
    simp only [Pi.sub_apply] at h₁ h₂
    linarith only [h₁, h₂]

def pair (z : Spacing → Spacing) (b : Spacing)
    (f g : RealTest) (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g)
    (h : ℝ) : Observable :=
  fun σ => read z b f hf h σ * read z b g hg h σ

theorem pair_zero (z : Spacing → Spacing) (b : Spacing)
    (f g : RealTest) (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) :
    pair z b f g hf hg 0 = fun σ => Cell.signal z b f σ * Cell.signal z b g σ := by
  unfold pair
  simp only [read_zero]

theorem pair_continuous (hS : IsRawField S) (z : Spacing → Spacing) (b : Spacing)
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) (h : ℝ) :
    Continuous (pair z b f g hf hg h) :=
  (read_continuous hS z b f hf h).mul (read_continuous hS z b g hg h)

theorem pair_error (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atBot (law ν S z) μ) (hf : HasCompactSupport ⇑f)
    (hg : HasCompactSupport ⇑g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ h : ℝ, |h| ≤ 1 →
      Real.sqrt (∫ σ, (pair z (mesh n) f g hf hg h σ -
        pair z (mesh n) f g hf hg 0 σ) ^ 2 ∂ν.toMeasure) ≤ C * |h| ^ 7 := by
  obtain ⟨A, ha, hf'⟩ := read_moment hν hS hl 4 f hf
  obtain ⟨B, hb, hg'⟩ := read_moment hν hS hl 4 g hg
  refine ⟨Real.sqrt (4 * (Real.sqrt A * Real.sqrt B)), by positivity, ?_⟩
  filter_upwards [hf', hg'] with n hn hn' h hh
  have hu := read_continuous hS z (mesh n) f hf
  have hv := read_continuous hS z (mesh n) g hg
  have hs := square_difference (hu 0) (hv 0) (hu h) (hv h)
    (hn 0 (by norm_num)).1 (hn' h hh).1 (hn h hh).2 (hn' h hh).2
  exact (Real.sqrt_le_sqrt hs).trans_eq (by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Smoothing
end

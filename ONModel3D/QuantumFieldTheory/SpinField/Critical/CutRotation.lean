module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutLimit

/-! Convert the real part of the four-charge observable to the
two real cross pairings by a common internal rotation of angle π/4.
All site coincidences are allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Cut

open MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped ComplexConjugate

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

def cross (i j : Fin N) (x y : Site) (σ : SpinConfiguration N) : ℝ :=
  (σ x).val i * (σ y).val j

def sumCross (i j : Fin N) (x y : Site) (σ : SpinConfiguration N) : ℝ :=
  cross i j x y σ + cross i j y x σ

def realPart (i j : Fin N) (x y : Site) (σ : SpinConfiguration N) : ℝ :=
  cross i i x y σ - cross j j x y σ

theorem continuous_cross (i j : Fin N) (x y : Site) : Continuous (cross i j x y) :=
  ((EuclideanSpace.proj i).continuous.comp (continuous_spin N x)).mul
    ((EuclideanSpace.proj j).continuous.comp (continuous_spin N y))

theorem continuous_sumCross (i j : Fin N) (x y : Site) : Continuous (sumCross i j x y) :=
  (continuous_cross i j x y).add (continuous_cross i j y x)

theorem continuous_realPart (i j : Fin N) (x y : Site) : Continuous (realPart i j x y) :=
  (continuous_cross i i x y).sub (continuous_cross j j x y)

theorem rotate_realPart (h : i ≠ j) (x y : Site) (σ : SpinConfiguration N) :
    realPart i j x y (rotate (planeRotation h (Real.pi/4)) σ) = sumCross i j x y σ := by
  have he (u : Site) :
      (rotate (planeRotation h (Real.pi/4)) σ u).val = planeRotation h (Real.pi/4) (σ u).val := rfl
  simp only [realPart,cross,he,planeRotation_first,planeRotation_second,
    Real.cos_pi_div_four,Real.sin_pi_div_four,sumCross]
  linear_combination
    (((σ x).val i * (σ y).val j + (σ y).val i * (σ x).val j) / 2) *
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem fourCharge_re (i j : Fin N) (x y a b : Site) (σ : SpinConfiguration N) :
    (fourCharge i j x y a b σ).re = realPart i j x y σ * realPart i j a b σ +
      sumCross i j x y σ * sumCross i j a b σ := by
  simp [fourCharge,Charge.coord,Complex.mul_re,Complex.mul_im,realPart,sumCross,cross]
  ring

theorem integral_fourCharge (hs : IsSpinSymmetric ν) (h : i ≠ j) (x y a b : Site) :
    (∫ σ, (fourCharge i j x y a b σ).re ∂ν.toMeasure) =
      2 * ∫ σ, sumCross i j x y σ * sumCross i j a b σ ∂ν.toMeasure := by
  have hc : Continuous fun σ => realPart i j x y σ * realPart i j a b σ :=
    (continuous_realPart i j x y).mul (continuous_realPart i j a b)
  have hd : Continuous fun σ => sumCross i j x y σ * sumCross i j a b σ :=
    (continuous_sumCross i j x y).mul (continuous_sumCross i j a b)
  have ht := hs.integral_rotate (planeRotation h (Real.pi/4)) hc
  simp only [rotate_realPart] at ht
  simp only [fourCharge_re]
  rw [integral_add (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hd.integrable_of_hasCompactSupport (.of_compactSpace _)),← ht,two_mul]

theorem integral_cross_nonneg (hp : HasPositiveSpinMoments ν) (i j : Fin N) (x y a b : Site) :
    0 ≤ ∫ σ, cross i j a b σ * cross i j x y σ ∂ν.toMeasure := by
  have h := hp 4 ![i,j,i,j] ![a,b,x,y]
  simpa [spinMoment,Fin.prod_univ_four,cross,mul_assoc] using h

theorem integral_sumCross (ν : ProbabilityMeasure (SpinConfiguration N))
    (i j : Fin N) (x y a b : Site) :
    (∫ σ, sumCross i j x y σ * sumCross i j a b σ ∂ν.toMeasure) =
      (∫ σ, cross i j a b σ * sumCross i j x y σ ∂ν.toMeasure) +
      ∫ σ, cross i j b a σ * sumCross i j x y σ ∂ν.toMeasure := by
  have hi (u v : Site) : Integrable
      (fun σ => cross i j u v σ * sumCross i j x y σ) ν.toMeasure :=
    ((continuous_cross i j _ _).mul (continuous_sumCross i j _ _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [← integral_add (hi a b) (hi b a)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
  dsimp only
  rw [mul_comm]
  exact add_mul _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Cut
end

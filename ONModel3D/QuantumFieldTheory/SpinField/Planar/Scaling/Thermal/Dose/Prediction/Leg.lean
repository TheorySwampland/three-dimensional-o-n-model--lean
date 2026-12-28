module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Product

/-! Decompose the magnetic pair into real coordinates. A constant
source carries a single term, supported at exactly the same two slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction

open Finset Forest Cumulant MeasureTheory NonGaussian Stress.Fixed
open NonGaussian.Threshold (boxDensity boxDensity_pos)
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
  {R n : ℕ} {s : Finset (Label n)} {x : Label n → LatticeBond}

def colors (flag : Bool) : Finset (Fin 2) := if flag then univ else {0}

theorem colors_nonempty (flag : Bool) : (colors flag).Nonempty := by
  cases flag <;> simp [colors]

theorem colors_card (flag : Bool) : (colors flag).card ≤ 2 := by
  cases flag <;> simp [colors]

def leg (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) (flag : Bool)
    (j : Fin 2) (e : LatticeBond) (σ : SpinConfiguration 2) : ℝ :=
  if e ∈ sites R then
    if flag then (σ e.1).val j / Real.sqrt (boxDensity ν R)
    else (R : ℝ)^3 / (box R).card
  else 0

theorem continuous_leg (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (flag : Bool) (j : Fin 2) (e : LatticeBond) : Continuous (leg ν R flag j e) := by
  unfold leg
  split_ifs <;> first | exact continuous_const |
    exact ((EuclideanSpace.proj j).continuous.comp (continuous_apply e.1).subtypeVal).div_const _

theorem magnetic_leg (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (x : Fin 2 → LatticeBond) (flag : Bool) (σ : SpinConfiguration 2) :
    Forest.magnetic ν R flag x σ =
      ∑ j ∈ colors flag, leg ν R flag j (x 0) σ * leg ν R flag j (x 1) σ := by
  by_cases h₁ : x 0 ∈ sites R
  · by_cases h₂ : x 1 ∈ sites R
    · cases flag
      · simp [Forest.magnetic,leg,colors,h₁,h₂,sq]
      · simp only [Forest.magnetic,leg,colors,h₁,h₂,↓reduceIte,div_mul_div_comm,
          Real.mul_self_sqrt (boxDensity_pos hν hR).le,← sum_div]
        rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
        congr 1
    · simp [leg,Forest.magnetic,h₂]
  · simp [leg,Forest.magnetic,h₁]

def group (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ) (M R K : ℕ)
    (x : Label n → LatticeBond) (flag : Bool) (j : Fin 2) (A : Finset (Label n)) :
    Observable := fun σ =>
  corrected ν T M R K x (A.filter heat) σ *
    ∏ i ∈ A, if heat i then 1 else leg ν R flag j (x i) σ

theorem continuous_group (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ)
    (M R K : ℕ) (x : Label n → LatticeBond) (flag : Bool) (j : Fin 2)
    (A : Finset (Label n)) : Continuous (group ν T M R K x flag j A) := by
  refine (continuous_corrected _ _ _ _ _ _ _).mul (continuous_finsetProd _ fun i _ => ?_)
  split_ifs
  · exact continuous_const
  · exact continuous_leg _ _ _ _ _

theorem group_empty (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ)
    (M R K : ℕ) (x : Label n → LatticeBond) (flag : Bool) (j : Fin 2)
    (σ : SpinConfiguration 2) : group ν T M R K x flag j ∅ σ = 1 := by
  open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition in
    simp [group, corrected, wick, Series.mul_empty, power]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest.Kernel

/-! # Corrected coefficients for a continuous external reading

For arbitrary continuous insertions the labels summed into the
source carry no auxiliary magnetic slots. First expand the vacuum
word, then integrate the insertion against the spin law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Word

open MeasureTheory PowerSeries
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Dose Dose.Forest

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ} {M R K : ℕ}

theorem coefficient (hR : 0 < R) {F : SpinConfiguration 2 → ℝ}
    (hF : Continuous F) (n : ℕ) :
    coeff n (series M R (Cumulant.vacuum ν T M R K) * source ν (score ν T M R) F) =
      mass M R (fun x : Fin n → LatticeBond =>
        ∫ σ, Cumulant.corrected ν T M R K x Finset.univ σ * F σ ∂ν.toMeasure) /
          n.factorial := by
  let v := Cumulant.vacuum ν T M R K
  let H (x : Fin n → LatticeBond) (σ : SpinConfiguration 2) :=
    Cumulant.corrected ν T M R K x Finset.univ σ * F σ
  have hi (x) : Integrable (H x) ν.toMeasure :=
    ((Cumulant.continuous_corrected _ _ _ _ _ _ _).mul hF).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he : mass M R (fun x => ∫ σ, H x σ ∂ν.toMeasure) =
      ∫ σ, mass M R (fun x => H x σ) ∂ν.toMeasure := by
    simp only [mass]
    rw [integral_div, integral_finsetSum _ fun x _ => hi x]
  have hw (σ) : mass M R (fun x => H x σ) =
      ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * (mass M R (v j) *
        (score ν T M R σ ^ (n-j) * F σ)) := by
    simp only [H,← Cumulant.word_corrected,v]
    rw [mass,← Finset.sum_mul,mul_div_right_comm]
    change mass M R (word v (fun e => thermal ν T M R e σ) n) * F σ = _
    rw [word_mass,sum_thermal hR]
    simp only [Finset.sum_mul,mul_assoc,v]
  have hj (j : ℕ) : Integrable (fun σ => (n.choose j : ℝ) *
      (mass M R (v j) * (score ν T M R σ ^ (n-j) * F σ))) ν.toMeasure :=
    (continuous_const.mul (continuous_const.mul
      (((continuous_score ν T M R).pow _).mul hF))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  change _ = mass M R (fun x => ∫ σ, H x σ ∂ν.toMeasure) / n.factorial
  rw [he]
  simp_rw [hw]
  rw [integral_finsetSum _ fun j _ => hj j]
  simp_rw [integral_const_mul]
  rw [source,series_mul]
  simp only [mul_assoc,v]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Word
end

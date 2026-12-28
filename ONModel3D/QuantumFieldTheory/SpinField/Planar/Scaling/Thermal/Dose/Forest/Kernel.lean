module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest.Mark

/-! The critical compensated kernel, with the two switchable magnetic
labels. Disintegration recovers the exact formal coefficients, including
the binomial factor for each number of vacuum labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest

open MeasureTheory PowerSeries
open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
  {M R : ℕ}

def kernel (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ) (M R : ℕ)
    (v : Vacuum) (n : ℕ) (flag : Bool) (x : Fin n ⊕ Fin 2 → LatticeBond) : ℝ :=
  ∫ σ, word v (fun e => thermal ν T M R e σ) n (x ∘ Sum.inl) *
    magnetic ν R flag (x ∘ Sum.inr) σ ∂ν.toMeasure

private theorem mass_integral {I : Type} [Fintype I] [DecidableEq I]
    (F : (I → LatticeBond) → SpinConfiguration 2 → ℝ) (h : ∀ x, Continuous (F x)) :
    mass M R (fun x => ∫ σ, F x σ ∂ν.toMeasure) =
      ∫ σ, mass M R (fun x => F x σ) ∂ν.toMeasure := by
  simp only [mass]
  rw [integral_div, integral_finsetSum _ fun x _ =>
    (h x).integrable_of_hasCompactSupport (.of_compactSpace _)]

theorem mass_kernel (hR : 0 < R) (v : Vacuum) (n : ℕ) (flag : Bool) :
    mass M R (kernel ν T M R v n flag) =
      ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * mass M R (v j) *
        ∫ σ, score ν T M R σ ^ (n-j) *
          (if flag then window ν R else 1) σ ∂ν.toMeasure := by
  have hw (x : Fin n → LatticeBond) : Continuous
      (fun σ => word v (fun e => thermal ν T M R e σ) n x) :=
    continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_finsetProd _ fun _ _ =>
      continuous_thermal ν T M R _)
  have hf : Continuous (if flag then window ν R else 1) := by
    split
    · exact continuous_window _ _
    · exact continuous_const
  calc
    _ = ∫ σ, mass M R (word v (fun e => thermal ν T M R e σ) n) *
        mass M R (fun y => magnetic ν R flag y σ) ∂ν.toMeasure := by
      simp_rw [← mass_split]
      exact mass_integral (fun x σ => word v (fun e => thermal ν T M R e σ) n
        (x ∘ Sum.inl) * magnetic ν R flag (x ∘ Sum.inr) σ)
        (fun x => (hw _).mul (continuous_magnetic _ _ _ _))
    _ = _ := by
      simp_rw [word_mass, sum_thermal hR, sum_magnetic M hR, Finset.sum_mul, mul_assoc]
      have hi (j : ℕ) : Integrable (fun σ => (n.choose j : ℝ) *
          (mass M R (v j) * (score ν T M R σ ^ (n-j) *
            (if flag then window ν R else 1) σ))) ν.toMeasure :=
        (continuous_const.mul (continuous_const.mul
          (((continuous_score ν T M R).pow _).mul hf))).integrable_of_hasCompactSupport
            (.of_compactSpace _)
      rw [integral_finsetSum _ fun j _ => hi j]
      simp_rw [integral_const_mul]

/-- Vacuum compensation before the position sum produces the common
formal multiplier of both critical source series. -/
theorem coeff_kernel (hR : 0 < R) (v : Vacuum) (n : ℕ) (flag : Bool) :
    coeff n (series M R v * source ν (score ν T M R) (if flag then window ν R else 1)) =
      mass M R (kernel ν T M R v n flag) / n.factorial := by
  rw [mass_kernel hR]
  exact series_mul M R v (fun k => ∫ σ, score ν T M R σ ^ k *
    (if flag then window ν R else 1) σ ∂ν.toMeasure) n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest
end

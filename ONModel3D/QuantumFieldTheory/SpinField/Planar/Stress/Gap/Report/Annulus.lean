module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Definition.Annulus

/-!
# Conditional comparison for the prescribed annular experiment

The report, its noise, and the two full-spin marginals are exactly
those entering the matching hypothesis.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open Critical NonGaussian MeasureTheory ProbabilityTheory Filter
open scoped Topology InnerProductSpace

variable {A s m : ℕ} {π : ProbabilityMeasure (Pattern 2 (annulus A s))}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {noise : ProbabilityMeasure ℝ}
    {a : Fin m → Site → SpinSpace 2} {C D : ℝ}

abbrev Values (s : ℕ) := ↥(shell s) → SpinSpace 2

def read (r : ℕ) (σ : Pattern 2 (annulus A s)) : Values r :=
  fun x => spinAt σ x.val

abbrev noiseLaw (noise : ProbabilityMeasure ℝ) (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m => noise.toMeasure

theorem continuous_spinAt (x : Site) :
    Continuous (fun σ : Pattern 2 (annulus A s) => spinAt σ x) := by
  by_cases hx : x ∈ annulus A s
  · simp only [spinAt, dite_eq_left hx]
    exact (continuous_apply _).subtypeVal
  · simp only [spinAt, dite_eq_right hx]
    exact continuous_const

theorem continuous_read (r : ℕ) :
    Continuous (read (A := A) (s := s) r) :=
  continuous_pi fun x => continuous_spinAt x.val

theorem continuous_report (A s : ℕ) (a : Fin m → Site → SpinSpace 2) :
    Continuous (report A s a) := by
  apply continuous_pi
  intro i
  exact ((continuous_apply i).comp continuous_snd).add
    (continuous_finsetSum _ fun x _ => continuous_const.inner (𝕜 := ℝ)
      ((continuous_spinAt x).comp continuous_fst))

variable {f : Values s → ℝ} {g H : Values (A * s) → ℝ}

theorem annulus_test (π : ProbabilityMeasure (Pattern 2 (annulus A s)))
    (noise : ProbabilityMeasure ℝ) (a : Fin m → Site → SpinSpace 2)
    (hf : Test f C) (hg : Test g D) (hpos : ∀ v, 0 ≤ g v) (hH : Test H 1) :
    ∃ w : (Fin m → ℝ) → ℝ, Test w 1 ∧
      |∫ σ, f (read s σ) * (g (read (A*s) σ) * H (read (A*s) σ)) ∂π.toMeasure| ≤
        (∫ ω, f (read s ω.1) * g (read (A*s) ω.1) * w (report A s a ω)
          ∂π.toMeasure.prod (noiseLaw noise m)) +
          4 * (C * D) * matchingError A s π noise a := by
  have hx := (continuous_read (A := A) (s := s) s).measurable
  have hz := (continuous_read (A := A) (s := s) (A*s)).measurable
  obtain ⟨w, hw, he⟩ := extract (μ := π.toMeasure.prod (noiseLaw noise m))
    (hx.comp measurable_fst) (hz.comp measurable_fst) (continuous_report A s a).measurable
    hf hg hpos hH
  let b := fun σ : Pattern 2 (annulus A s) =>
    f (read s σ) * (g (read (A*s) σ) * H (read (A*s) σ))
  have hi : (∫ ω, b ω.1 ∂π.toMeasure.prod (noiseLaw noise m)) =
      ∫ σ, b σ ∂π.toMeasure := by
    rw [integral_fun_fst, probReal_univ, one_smul]
  refine ⟨w, hw, ?_⟩
  rw [← hi]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end

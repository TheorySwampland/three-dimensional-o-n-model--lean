module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.BondPlane
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Cubic
public import Mathlib.Probability.Moments.Covariance

/-! One doubling step for the zero-field chessboard estimate in tile (3).
Center a continuous lower-half function and use bond-plane reflection
positivity. The bond reflection preserves the periodic law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Chess

open MeasureTheory PhaseDiagram PhaseDiagram.Periodic
open StatMech.FrontierA
open QuantumFieldTheory.SpinField.Critical
  (integral_torusLaw_affine dyadicReindex preservesBonds_dyadic bond_torusLaw_nonneg)

variable {N : ℕ+} {β : ℝ} {k : ℕ}

theorem integral_mirror (β : ℝ) (d : Fin 3) (F : Config N k → ℝ) :
    (∫ σ, F (σ ∘ isingTorusReflectSite d) ∂(torusLaw N β (dyadicProjection k)).toMeasure) =
      ∫ σ, F σ ∂(torusLaw N β (dyadicProjection k)).toMeasure := by
  let ε (i : Fin 3) : ℤ := if i = d then -1 else 1
  have hε (i : Fin 3) : ε i = 1 ∨ ε i = -1 := by unfold ε; split <;> simp
  let π : Equiv.Perm (Fin 3) := Equiv.refl _
  let R := dyadicReindex k π ε hε
  let t : DyadicTorus k := Pi.single d (-1)
  have he (x : DyadicTorus k) : isingTorusReflectSite d x = t + R x := by
    funext i
    by_cases hi : i = d
    · subst i
      simp only [isingTorusReflectSite_apply_same, isingTorusReflectCoord_eq_neg_sub_one]
      simp [t, R, dyadicReindex, ε, π]
      ring
    simp [isingTorusReflectSite_apply_of_ne d i hi, t, R, dyadicReindex, ε, π, hi]
  simp only [Function.comp_def, he]
  exact integral_torusLaw_affine (dyadicProjection k) R π.symm
    (preservesBonds_dyadic k π ε hε) t β F

theorem square_le (hβ : 0 ≤ β) (d : Fin 3) (F : Config N k → ℝ) (hc : Continuous F)
    (hd : DependsOn F {x | isingTorusInLowerHalf d x}) :
    (∫ σ, F σ ∂(torusLaw N β (dyadicProjection k)).toMeasure)^2 ≤
      ∫ σ, F σ * F (σ ∘ isingTorusReflectSite d)
        ∂(torusLaw N β (dyadicProjection k)).toMeasure := by
  let μ := (torusLaw N β (dyadicProjection k)).toMeasure
  let G (σ : Config N k) := F (σ ∘ isingTorusReflectSite d)
  have hG : Continuous G := hc.comp (continuous_pi fun x =>
    continuous_apply (isingTorusReflectSite d x))
  have he : (∫ σ, G σ ∂μ) = ∫ σ, F σ ∂μ := integral_mirror β d F
  have hp : 0 ≤ ProbabilityTheory.covariance F G μ := by
    rw [ProbabilityTheory.covariance, he]
    exact bond_torusLaw_nonneg hβ d (fun σ => F σ - ∫ ω, F ω ∂μ)
      (hc.sub continuous_const) (fun _ _ heq => congrArg (· - ∫ ω, F ω ∂μ) (hd heq))
  rw [ProbabilityTheory.covariance_eq_sub (hc.memLp_of_hasCompactSupport (.of_compactSpace _))
    (hG.memLp_of_hasCompactSupport (.of_compactSpace _)), he] at hp
  rw [sq]
  exact sub_nonneg.mp hp

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Chess
end

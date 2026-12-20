module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Radial

/-! Subtract the two radial identities in continuity/resample.md (4).
Both the divergence and the remaining inner products are readings of
the projected law, so they cancel before the individual bonds are compared. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden

open MeasureTheory
open scoped InnerProductSpace
open QuantumFieldTheory.SpinField.Critical.Activation (Record pr continuous_pr)

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem radial_sum_eq (hβ : 0 < β) (hij : i ≠ j)
    (hμ : IsGibbsState β μ) (hν : IsGibbsState β ν)
    (hp : ν.toMeasure.map (pr i j) = μ.toMeasure.map (pr i j)) (x : Site) :
    (∑ e ∈ incidentBonds {x}, ∫ σ, outerSquare x (pr i j σ) * planePair i j x (far x e) σ
      ∂μ.toMeasure) =
    ∑ e ∈ incidentBonds {x}, ∫ σ, outerSquare x (pr i j σ) * planePair i j x (far x e) σ
      ∂ν.toMeasure := by
  let A := incidentBonds {x}
  let L (U : Record i j) := (((Finset.univ.erase i).erase j).card : ℝ) *
    (1 - outerSquare x U) - 2 * outerSquare x U
  let H (U : Record i j) :=
    ∑ e ∈ A, (1 - outerSquare x U) * ⟪(U x).val,(U (far x e)).val⟫_ℝ
  let K (e : LatticeBond) (σ : SpinConfiguration N) :=
    outerSquare x (pr i j σ) * planePair i j x (far x e) σ
  have hq := continuous_outerSquare (i := i) (j := j) x
  have hL : Continuous L := (continuous_const.mul (continuous_const.sub hq)).sub
    (continuous_const.mul hq)
  have hc (y : Site) : Continuous (fun U : Record i j => (U y).val) :=
    continuous_subtypeVal.comp (continuous_apply y)
  have hH : Continuous H := continuous_finsetSum _ fun e _ =>
    (continuous_const.sub hq).mul ((hc x).inner (𝕜 := ℝ) (hc (far x e)))
  have hK (e) : Continuous (K e) :=
    (hq.comp (continuous_pr i j)).mul (continuous_planePair i j x (far x e))
  have he (ρ : ProbabilityMeasure (SpinConfiguration N)) (hg : IsGibbsState β ρ) :
      (∫ U, L U ∂ρ.toMeasure.map (pr i j)) =
        β * ((∑ e ∈ A, ∫ σ, K e σ ∂ρ.toMeasure) - ∫ U, H U ∂ρ.toMeasure.map (pr i j)) := by
    have hsum : Continuous (fun σ => ∑ e ∈ A, K e σ) := continuous_finsetSum _ fun e _ => hK e
    have hH' : Continuous (fun σ => H (pr i j σ)) := hH.comp (continuous_pr i j)
    rw [integral_map (continuous_pr i j).aemeasurable hL.aestronglyMeasurable,
      integral_map (continuous_pr i j).aemeasurable hH.aestronglyMeasurable,
      ← integral_finsetSum _ (fun e _ => (hK e).integrable_of_hasCompactSupport
        (.of_compactSpace _)),
      ← integral_sub (hsum.integrable_of_hasCompactSupport (.of_compactSpace _))
        (hH'.integrable_of_hasCompactSupport (.of_compactSpace _))]
    simp only [H,← Finset.sum_sub_distrib]
    exact hidden_variation hg hij x
  have h := he ν hν
  rw [hp,he μ hμ] at h
  exact sub_left_inj.mp (mul_left_cancel₀ hβ.ne' h)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden
end

module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Gap

/-! Subtract the reading with the two inputs drawn independently.
Readings of the second input alone cancel exactly. This eliminates the
normalizing denominator before using stationarity, os/vector/surface.md,
lines 12–40. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter
open scoped Topology

open MeasureTheory LayerChain Prism Separation PhaseDiagram

variable {N : ℕ+} {k : Fin 3} {B : Finset Site} {β : ℝ} {r : ℕ} {t : ℤ}
    {μ ν ρ : ProbabilityMeasure (SpinConfiguration N)}

variable (μ : ProbabilityMeasure (SpinConfiguration N))

def contrast (F : SpinConfiguration N × SpinConfiguration N → ℝ) : ℝ :=
  (∫ σ, F (σ,σ) ∂μ.toMeasure) - ∫ z, F z ∂μ.toMeasure.prod μ.toMeasure

variable {F G : SpinConfiguration N × SpinConfiguration N → ℝ}

theorem contrast_add (hF : Continuous F) (hG : Continuous G) :
    contrast μ (fun z => F z + G z) = contrast μ F + contrast μ G := by
  have hi : Continuous (fun σ => F (σ,σ)) := hF.comp (continuous_id'.prodMk continuous_id')
  have hj : Continuous (fun σ => G (σ,σ)) := hG.comp (continuous_id'.prodMk continuous_id')
  rw [contrast,contrast,contrast,integral_add
    (hi.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hj.integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_add (hF.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hG.integrable_of_hasCompactSupport (.of_compactSpace _)),add_sub_add_comm]

theorem contrast_snd (hF : Continuous F) {G : SpinConfiguration N → ℝ}
    (hG : Continuous G) :
    contrast μ (fun z => F z - G z.2) = contrast μ F := by
  have hi : Continuous (fun σ => F (σ,σ)) := hF.comp (continuous_id'.prodMk continuous_id')
  have hj : Continuous (fun z : SpinConfiguration N × SpinConfiguration N => G z.2) :=
    hG.comp continuous_snd
  rw [contrast,contrast,integral_sub
    (hi.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hG.integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_sub (hF.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hj.integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_prod _ (hj.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [integral_const,probReal_univ,one_smul,sub_sub_sub_cancel_right]

theorem charge_self (k : Fin 3) (B : Finset Site) (hβ : 0 ≤ β) (r : ℕ) (t : ℤ) :
    charge k B hβ r t μ μ = contrast μ (Function.uncurry (middleLog k B hβ r t)) := by
  let F := Function.uncurry (middleLog (N := N) k B hβ r t)
  have hc : Continuous F := continuous_middleLog N k B hβ r t
  have hd : Continuous (fun z : SpinConfiguration N × SpinConfiguration N => F (z.1,z.1)) :=
    hc.comp (continuous_fst.prodMk continuous_fst)
  refine Eq.trans (integral_prod (μ := μ.toMeasure) (ν := μ.toMeasure)
    (Function.uncurry (gap k B hβ r t))
    ((continuous_gap N k B hβ r t).integrable_of_hasCompactSupport (.of_compactSpace _))).symm ?_
  change (∫ z, F (z.1,z.1) - F z ∂μ.toMeasure.prod μ.toMeasure) = contrast μ F
  rw [integral_sub (hd.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)),contrast,
    integral_prod _ (hd.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [integral_const,probReal_univ,one_smul]

variable {μ}

theorem contrast_rows (ht : IsTranslationInvariant μ) (k : Fin 3) (B : Finset Site)
    (t u : ℤ) (F : C(Pattern N B × Pattern N B,ℝ)) :
    contrast μ (fun z => F (rowAt k B t z.2,rowAt k B u z.1)) =
      (∫ σ, F (rowAt k B t σ,rowAt k B u σ) ∂μ.toMeasure) -
        ∫ x, ∫ y, F (x,y) ∂(rowLaw B μ).toMeasure ∂(rowLaw B μ).toMeasure := by
  have hc : Continuous (fun z : SpinConfiguration N × SpinConfiguration N =>
      F (rowAt k B t z.2,rowAt k B u z.1)) :=
    F.continuous.comp (((continuous_rowAt _ _ _).comp continuous_snd).prodMk
      ((continuous_rowAt _ _ _).comp continuous_fst))
  rw [contrast,integral_prod_symm _ (hc.integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_pair_independent ht k B t u F]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end

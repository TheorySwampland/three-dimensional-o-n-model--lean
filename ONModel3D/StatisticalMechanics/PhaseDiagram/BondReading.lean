module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.TwoPoint
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Extreme
public import ONModel3D.StatisticalMechanics.Specification

/-! Continuous tests of finitely many nearest-neighbour inner products.
The Gibbs identity is applied to these functions on the full configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

abbrev LatticeBond := Site × Fin 3

def bondValue (N : ℕ+) (e : LatticeBond) : C(SpinConfiguration N,ℝ) :=
  ⟨_,continuous_spin_inner N e.1 (target e)⟩

theorem bondValue_apply (e : LatticeBond) (σ : SpinConfiguration N) :
    bondValue N e σ = ⟪(σ e.1).val,(σ (target e)).val⟫_ℝ := rfl

theorem abs_bondValue_le (e : LatticeBond) (σ : SpinConfiguration N) : |bondValue N e σ| ≤ 1 := by
  simpa only [bondValue_apply,← Real.norm_eq_abs,norm_eq_of_mem_sphere,mul_one] using
    norm_inner_le_norm (𝕜 := ℝ) (σ e.1).val (σ (target e)).val

theorem readings_bondValue (ht : IsTranslationInvariant ν) (e : LatticeBond) :
    readings ν (bondValue N e) = spinTwoPoint ν (Pi.single e.2 1) := by
  have h := integral_spin_inner_eq ht e.1 (target e)
  rw [target,add_sub_cancel_left] at h
  exact h

def bondSum (N : ℕ+) (S : Finset LatticeBond) (d : LatticeBond → ℝ) :
    C(SpinConfiguration N,ℝ) := ∑ e ∈ S, d e • bondValue N e

theorem bondSum_apply (S : Finset LatticeBond) (d : LatticeBond → ℝ) (σ : SpinConfiguration N) :
    bondSum N S d σ = ∑ e ∈ S, d e * bondValue N e σ := by
  simp only [bondSum,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]

def bondTilt (N : ℕ+) (S : Finset LatticeBond) (d : LatticeBond → ℝ) :
    C(SpinConfiguration N,ℝ) :=
  ⟨fun σ => Real.exp (-bondSum N S d σ),(bondSum N S d).continuous.neg.rexp⟩

theorem bondTilt_apply (S : Finset LatticeBond) (d : LatticeBond → ℝ) (σ : SpinConfiguration N) :
    bondTilt N S d σ = Real.exp (-(∑ e ∈ S, d e * bondValue N e σ)) := by
  change Real.exp (-bondSum N S d σ) = _
  rw [bondSum_apply]

theorem continuous_readings_test (F : C(SpinConfiguration N,ℝ)) :
    Continuous fun μ => readings μ F :=
  ProbabilityMeasure.continuous_integral_continuousMap F

theorem continuous_update_reading (β : ℝ) (Λ : Finset Site) (F : C(SpinConfiguration N,ℝ)) :
    Continuous fun σ => readings (updateLaw β Λ σ) F :=
  (continuous_readings_test F).comp (continuous_updateLaw N β Λ)

theorem integrable_update_reading (β : ℝ) (Λ : Finset Site) (F : C(SpinConfiguration N,ℝ))
    (ν : ProbabilityMeasure (SpinConfiguration N)) :
    Integrable (fun σ => readings (updateLaw β Λ σ) F) ν.toMeasure :=
  (continuous_update_reading β Λ F).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem gibbs_reading (hg : IsGibbsState β ν) (Λ : Finset Site)
    (F : C(SpinConfiguration N,ℝ)) :
    readings ν F = ∫ σ, readings (updateLaw β Λ σ) F ∂ν.toMeasure :=
  integral_update_of_gibbs hg Λ
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))


/-- Positive sign, counting the three outgoing bonds at the origin once. -/
def meanBondSum (ν : ProbabilityMeasure (SpinConfiguration N)) : ℝ :=
  ∑ i : Fin 3, spinTwoPoint ν (Pi.single i 1)

theorem continuous_meanBondSum (N : ℕ+) : Continuous (meanBondSum (N := N)) :=
  continuous_finsetSum _ fun i _ => continuous_spinTwoPoint N (Pi.single i 1)

theorem meanBondSum_eq (ht : IsTranslationInvariant ν) (x : Site) :
    meanBondSum ν = ∑ i : Fin 3, readings ν (bondValue N (x,i)) :=
  Finset.sum_congr rfl fun i _ => (readings_bondValue ht (x,i)).symm


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end

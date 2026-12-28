module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Endpoint
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Read a finite table of bonds under the full bond experiment.
The restricted table is sampled only once. Integrating the remaining
bonds does not modify the spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Topology ComplexConjugate

open Delete ProbabilityTheory

variable {Λ : Finset Site} {J : LatticeBond → ℝ}

def chance (J : LatticeBond → ℝ) (w : Table Λ) (σ : SpinConfiguration 2) :=
  ∏ a : Bit (Edge Λ),
    if w a then Bond.opening J a.2 a.1.val σ else 1 - Bond.opening J a.2 a.1.val σ

theorem continuous_chance (J : LatticeBond → ℝ) (w : Table Λ) :
    Continuous (chance J w) := by
  refine continuous_finsetProd _ fun a _ => ?_
  split
  · exact Bond.continuous_opening ..
  · exact continuous_const.sub (Bond.continuous_opening ..)

theorem chance_eq (hJ : 0 ≤ J) (w : Table Λ) (σ : SpinConfiguration 2) :
    (Bond.kernel J σ).real (table Λ ⁻¹' {w}) = chance J w σ := by
  rw [table_eq, Bond.cylinder hJ, chance, Fintype.prod_prod_type, Finset.prod_comm]
  rfl

theorem integral_table (hJ : 0 ≤ J) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (A : Finset (Table Λ)) {F : SpinConfiguration 2 → ℝ} (hF : Continuous F) :
    (∫ ω, (table Λ ⁻¹' (A : Set (Table Λ))).indicator (fun a => F a.1) ω
      ∂(Bond.law J μ).toMeasure) = ∑ w ∈ A, ∫ σ, F σ * chance J w σ ∂μ.toMeasure := by
  let S := table Λ ⁻¹' (A : Set (Table Λ))
  have hm : MeasurableSet S := measurable_table Λ (Finset.measurableSet A)
  have hI : Integrable (fun ω : Bond.Sample => F ω.1) (Bond.law J μ).toMeasure := by
    refine (integrable_map_measure hF.aestronglyMeasurable measurable_fst.aemeasurable).mp ?_
    rw [Bond.map_spin]
    exact hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he := Kernel.integral_comp (η := Bond.kernel J) (κ := Kernel.const Unit μ.toMeasure)
    (a := ()) (hI.indicator hm)
  refine he.trans ?_
  have hi (w : Table Λ) : Integrable (fun σ => F σ * chance J w σ) μ.toMeasure :=
    (hF.mul (continuous_chance ..)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_finsetSum _ fun w _ => hi w]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have hu : S = ⋃ w ∈ A, table Λ ⁻¹' {w} := by
    ext ω
    simp [S]
  have hd : Set.PairwiseDisjoint (A : Set (Table Λ)) fun w => table Λ ⁻¹' {w} := by
    intro u _ v _ huv
    exact Set.disjoint_left.mpr fun z hz hz' =>
      huv (((show table Λ z = u from hz).symm).trans hz')
  change (∫ ω, S.indicator (fun a => F a.1) ω ∂Bond.kernel J σ) = _
  rw [integral_indicator hm]
  have hz : (fun a : Bond.Sample => F a.1) =ᵐ[(Bond.kernel J σ).restrict S] fun _ => F σ :=
    (ae_restrict_of_ae (Bond.keeps J σ)).mono fun _ h => congrArg F h
  rw [integral_congr_ae hz, setIntegral_const, smul_eq_mul, hu,
    measureReal_biUnion_finset hd (fun w _ => measurable_table Λ (measurableSet_singleton w)),
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ => by rw [chance_eq hJ, mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth
end

module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.Stability
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.Aligned
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.Joint
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.Fold
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.DominatedPhase

/-! A stationary Gibbs state maximizing one coordinate is unique
and pure. To prove purity the second law may be any bounded Gibbs
summand and need not itself be stationary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Face

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField
open Critical.Activation (pr exists_residual)
open scoped ENNReal NNReal

variable {N : ℕ+} {β : ℝ} {e i j : Fin N}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem exists_hidden_pair (hN : 3 ≤ N.val) (e : Fin N) :
    ∃ i j : Fin N, i ≠ j ∧ e ≠ i ∧ e ≠ j := by
  obtain ⟨i⟩ := exists_residual hN e e
  obtain ⟨j⟩ := exists_residual hN e i.val
  exact ⟨i.val,j.val,j.property.2.symm,i.property.1.symm,j.property.1.symm⟩

theorem Dominated.order (hν : Dominated β e ν)
    (hij : i ≠ j) (hβ : 0 < β) (hei : e ≠ i) (hej : e ≠ j) :
    AmplitudeOrder i j β ν :=
  fun hh hf => gap_nonneg hij hβ.le hei hej hν hh hf

theorem IsMaximal.eq_of_projected (hμ : IsMaximal β e μ) (hν : Dominated β e ν)
    (hij : i ≠ j) (hβ : 0 < β) (hei : e ≠ i) (hej : e ≠ j)
    (hp : μ.toMeasure.map (pr i j) = ν.toMeasure.map (pr i j)) : μ = ν := by
  have hs := hμ.saturated hij hβ hei hej
  have ht := transfer_saturated hs hβ hij hei.symm hej.symm hμ.dominated hν hp
  refine equal_of_joint hij hβ hei hej hμ.dominated hν ?_
  exact AmplitudeOrder.joint_eq (hμ.dominated.order hij hβ hei hej)
    (hν.order hij hβ hei hej) hs ht hp

theorem IsMaximal.unique (hμ : IsMaximal β e μ) (hN : 3 ≤ N.val)
    (hβ : 0 < β) (hν : IsMaximal β e ν) : μ = ν := by
  obtain ⟨i,j,hij,hei,hej⟩ := exists_hidden_pair hN e
  exact hμ.eq_of_projected hν.dominated hij hβ hei hej
    (stationary_projected_eq hij hβ hei hej hμ hν)

theorem IsMaximal.pure (hμ : IsMaximal β e μ) (hN : 3 ≤ N.val) (hβ : 0 < β) :
    IsPureGibbsState β μ := by
  obtain ⟨i,j,hij,hei,hej⟩ := exists_hidden_pair hN e
  apply Critical.pure_of_dominated hμ.gibbs
  intro ν hν C hc
  have ha : ν.toMeasure ≪ μ.toMeasure := by
    apply Measure.absolutelyContinuous_of_le_smul (c := (C : ℝ≥0∞))
    rwa [Measure.coe_nnreal_smul]
  exact (hμ.eq_of_projected ⟨hν,μ,hμ,ha⟩ hij hβ hei hej
    (projected_eq hij hβ hei hej hμ hμ hμ.gibbs hν (C := 1) (by simp) hc)).symm

theorem exists_unique_maximal (hN : 3 ≤ N.val) (hβ : 0 < β) (e : Fin N) :
    ∃! μ : ProbabilityMeasure (SpinConfiguration N), IsMaximal β e μ := by
  obtain ⟨μ,hμ,_⟩ := exists_maximal β e
  exact ⟨μ,hμ,fun _ hν => hν.unique hN hβ hμ⟩

end Face

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end

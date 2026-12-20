module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallSplit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallKernel

/-! Each bond crossing an edge plane contributes one scalar feature per
spin component. The feature is read on the closed positive side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Wall

open scoped Classical

namespace Plane

variable {N : ℕ+} {Λ : Finset Site} (p : Plane)

def front (e : LatticeBond) : Site :=
  if p.flip e.1 ∈ p.side then p.flip e.1 else e.1

theorem front_mem (e : LatticeBond) : p.front e ∈ p.closedSide := by
  unfold front
  split
  · exact p.disjoint _ (by assumption)
  · assumption

theorem seam_eq {e : LatticeBond} (he : e ∈ p.seam Λ) (σ : SpinConfiguration N) :
    bondValue N e σ = ⟪(σ (p.front e)).val,(σ (p.flip (p.front e))).val⟫_ℝ := by
  rw [bondValue_apply,← p.seam_flip he,front]
  split
  · rw [p.twice,real_inner_comm]
  · rfl

def feature (s : Spin N) (Λ : Finset Site) (i : ↥(p.seam Λ) × Fin N) :
    C(Pattern N Λ,ℝ) :=
  ⟨fun ω => (fill s Λ ω (p.front i.1.val)).val i.2,
    (PiLp.continuous_apply 2 _ i.2).comp
      ((continuous_spin N _).comp (continuous_fill s Λ))⟩

theorem feature_reads (hs : Stable p.flip Λ) (s : Spin N) (i : ↥(p.seam Λ) × Fin N) :
    (p.finite hs).ReadsHalf (p.feature s Λ i) := by
  intro ω ξ he
  change (fill s Λ ω _).val _ = (fill s Λ ξ _).val _
  rw [p.fill_eq hs s (p.front_mem _) he]

theorem seam_eq_features (hs : Stable p.flip Λ) (s : Spin N) (ω : Pattern N Λ) :
    (∑ e ∈ p.seam Λ, bondValue N e (fill s Λ ω)) =
      ∑ i, p.feature s Λ i ω * p.feature s Λ i (ω ∘ (p.finite hs).flip) := by
  rw [← Finset.sum_attach,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  rw [p.seam_eq e.property,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.inner_apply]
  simp only [feature,ContinuousMap.coe_mk,p.fill_flip,Function.comp_apply]

theorem weighted_nonneg {β : ℝ} (hβ : 0 ≤ β) (hs : Stable p.flip Λ) (s : Spin N)
    {A : Pattern N Λ → ℝ} (ha : (p.finite hs).ReadsHalf A) (hc : Continuous A) :
    0 ≤ ∫ ω, A (ω ∘ (p.finite hs).flip) * A ω * Real.exp (β * energy s Λ ω)
      ∂spinProduct N ↥Λ := by
  have he (ω : Pattern N Λ) :
      energy s Λ ω = p.inside s Λ ω +
        ∑ i, p.feature s Λ i ω * p.feature s Λ i (ω ∘ (p.finite hs).flip) := by
    rw [p.energy_split,p.seam_eq_features hs]
  simp_rw [he]
  exact Wall.integral_nonneg (p.finite hs) hβ (p.splits_inside hs s)
    (p.continuous_inside s Λ) ha hc _ (p.feature_reads hs s)

end Plane

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end

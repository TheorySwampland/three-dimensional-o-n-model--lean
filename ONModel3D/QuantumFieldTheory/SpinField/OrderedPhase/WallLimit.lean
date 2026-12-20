module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallCross
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallGeometryPlane
public import ONModel3D.StatisticalMechanics.PhaseDiagram.StrongMixing

/-! Symmetric exhaustions for a constant boundary spin. The limit is the
same for all three types of planes. Reflection positivity on continuous
local tests passes to local square-integrable observables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Wall

open scoped Classical

open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem Plane.continuousReflection (p : Plane) (hβ : 0 ≤ β) {Λ : Finset Site}
    (hs : Stable p.flip Λ) (s : Spin N) :
    Critical.ContinuousReflection (updateLaw β Λ (fun _ => s)) p.closedSide p.flip := by
  intro A _ hA F hc hd
  let G : C(SpinConfiguration N,ℝ) :=
    ⟨fun σ => F σ * F (σ ∘ p.flip),
      hc.mul (hc.comp (continuous_pi fun x => continuous_apply (p.flip x)))⟩
  change 0 ≤ ∫ σ, G σ ∂(updateLaw β Λ (fun _ => s)).toMeasure
  rw [integral_updateLaw,resample,finiteExpectation]
  apply div_nonneg _ (partition_pos _ _ _).le
  refine (p.weighted_nonneg hβ hs s (p.readsHalf hs s hA hd) (hc.comp (continuous_fill s Λ))).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with ω
  rw [p.fill_flip,mul_comm (F (fill s Λ ω ∘ p.flip)),
    Pressure.weight_energy β Λ (fun _ => s)]
  rfl

def Plane.region (p : Plane) (r : ℕ) : Finset Site := box r ∪ (box r).image p.flip

theorem Plane.region_stable (p : Plane) (r : ℕ) : Stable p.flip (p.region r) := by
  intro x
  have he (y : Site) : y ∈ (box r).image p.flip ↔ p.flip y ∈ box r := by
    constructor
    · intro h
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      rwa [p.twice]
    · exact fun h => Finset.mem_image.mpr ⟨_,h,p.twice _⟩
  simp only [region,Finset.mem_union,he,p.twice x,or_comm]

/-- A common limit for all exhausting sequences with the given fixed spin. -/
def BoundaryLimit (β : ℝ) (s : Spin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ Ω : ℕ → Finset Site, (∀ S : Finset Site, ∀ᶠ n in atTop, S ⊆ Ω n) →
    Tendsto (fun n => updateLaw β (Ω n) (fun _ => s)) atTop (𝓝 ν)

variable {s : Spin N}

theorem BoundaryLimit.continuousReflection (h : BoundaryLimit β s ν) (hβ : 0 ≤ β) (p : Plane) :
    Critical.ContinuousReflection ν p.closedSide p.flip := by
  have ht := h p.region fun S => (eventually_subset_box S).mono fun _ hS =>
    hS.trans Finset.subset_union_left
  apply Critical.continuousReflection_of_tendsto ht
  intro A ha hb F hc hd
  exact Eventually.of_forall fun r =>
    p.continuousReflection hβ (p.region_stable r) s A ha hb F hc hd

theorem BoundaryLimit.cubic (h : BoundaryLimit β s ν) : Critical.HasCubicSymmetry ν := by
  apply Critical.cubic_of_tendsto (h box eventually_subset_box)
  refine Eventually.of_forall fun r π ε hε => ?_
  exact measurePreserving_updateLaw β s (signedPermutation_mapsBonds π ε hε)
    (signedPermutation_bijective π ε hε) (signedPermutation_stable π ε hε r)

theorem BoundaryLimit.reflectionPositive (h : BoundaryLimit β s ν) (hβ : 0 ≤ β)
    (ht : IsTranslationInvariant ν) (hp : IsPureGibbsState β ν) (hg : IsGibbsState β ν) :
    IsReflectionPositiveState ν.toMeasure := by
  apply reflectionPositive_of_pure ht hp hg h.cubic
  · intro i
    refine Critical.axis_all_offsets ht h.cubic i ?_ ?_
    · simpa only [sitePlane_flip,sitePlane_closedSide] using
        h.continuousReflection hβ (sitePlane i)
    · simpa only [bondPlane_flip,bondPlane_closedSide] using
        h.continuousReflection hβ (bondPlane i)
  · intro i j hij ε hε
    apply Critical.diagonal_all_offsets ht h.cubic i j hij ε hε
    simpa only [diagonalPlane_flip,diagonalPlane_closedSide] using
      h.continuousReflection hβ (diagonalPlane i j hij ε hε)

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Liouville
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Ward

/-!
# The separated pair test from the translated chart
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Construction Construction.ContactGrid
open Construction.Response (mesh)

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {A : Grading.Action W} {w : W}

theorem Chart.constant (H : Chart A w) (hl : A.laplace w = 0) :
    H.F 0 w = H.q := by
  have hr : Regular H.S (fun t => H.F t w) := by
    refine ⟨H.cont,fun t ht => H.ward.trace ht hl,fun t => ?_⟩
    by_cases ht : t ∈ H.S
    · exact SmallAt.of_abs (H.small t ht)
    exact SmallAt.of_continuous (H.cont t ht)
  obtain ⟨u,hu,he⟩ := H.cluster
  exact hr.limit_value H.bounded H.origin hu he

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {U V : PointSource n} {x : ℕ → Site} {y : Point 2} {c : ℝ}

theorem pair_factor (hl : A.laplace w = 0) (hf : Pair ν z U V x y c A w) :
    PairFactor ν z U V x y c := by
  intro m l ζ hζ h₀ hy ξ hξ
  obtain ⟨H,hH⟩ := hf m l ζ hζ h₀ hy ξ hξ
  rwa [H.constant hl,sub_self] at hH


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end

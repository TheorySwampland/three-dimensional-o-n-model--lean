module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Bound

/-! The bounded support needed for the quarter turn. The lower bound concerns only the observed plane, and no lower bound is imposed on original or central radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing

open Finset MeasureTheory Real
open Four.Stream (Graph Base World Snapshot Center Index now)
open Rotation (turn snapshot rate)
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal NNReal ComplexConjugate Topology

variable {N : ℕ+} {V E : Type} (G : Graph N V E)

def Good (s K : ℝ) (x : Snapshot N V E) : Prop :=
  ∀ θ ∈ Set.Icc (0:ℝ) (π/2), Flow.Bounded K (turn G θ x.1) ∧
    ∀ i, G.T (turn G θ x.1) s x.2 true i ∈ Set.Icc (1/2:ℝ) 2

theorem good_of_small {s K b : ℝ} {x : Snapshot N V E}
    (hb : 0 < b) (hK : b * K ≤ 1/8) (hs : s ∈ Ito.slab b)
    (hq : ∀ θ ∈ Set.Icc (0:ℝ) (π/2), Flow.Bounded K (turn G θ x.1))
    (hx : Flow.Small x.2) : Good G s K x :=
  fun θ hθ => ⟨hq θ hθ,(hq θ hθ).radius G hb hK hs hx true⟩

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def total (t : E → ℝ) (s θ : ℝ) (x : Snapshot N V E) :=
  ∑ i, rate G t s (snapshot G θ x) i

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing
end

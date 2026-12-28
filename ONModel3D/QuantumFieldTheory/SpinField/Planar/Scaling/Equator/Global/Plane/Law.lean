module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Stage

/-! Pass the pinning laws to the full angle record. Only finitely
many entries of the entropy table enter any one of these inequalities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Partition

variable {μ : ProbabilityMeasure (Bit → Bool)} {U : Finset Sweep.Site}

def Converges (μ : ProbabilityMeasure (Bit → Bool)) (U : Finset Sweep.Site) : Prop :=
  ∀ Z A, Tendsto (fun k => stage μ U k Z A) atTop (𝓝 (profile μ U Z A))

theorem Converges.info_limit (h : Converges μ U) (Z A B : Finset Sweep.Site) :
    Tendsto (fun k => info (stage μ U k) Z A B) atTop (𝓝 (info (profile μ U) Z A B)) :=
  (((h _ _).add (h _ _)).sub (h _ _)).sub (h _ _)

theorem Converges.law (h : Converges μ U) : Law U (profile μ U) := by
  constructor
  · intro Z hZ
    exact tendsto_nhds_unique_of_eventuallyEq (h Z ∅) tendsto_const_nhds
      (.of_forall fun k => (stage_law μ U k).empty Z hZ)
  · intro Z hZ A B hd hu
    exact tendsto_nhds_unique_of_eventuallyEq (h Z A) (h Z B)
      (.of_forall fun k => (stage_law μ U k).pure Z hZ A B hd hu)
  · intro Z hZ A B
    exact le_of_tendsto_of_tendsto ((h Z _).add (h Z _)) ((h Z A).add (h Z B))
      (.of_forall fun k => (stage_law μ U k).submodular Z hZ A B)
  · intro Z E A hZ hE hA
    exact le_of_tendsto_of_tendsto ((h Z A).sub (h (Z ∪ E) A)) (h.info_limit Z E A)
      (.of_forall fun k => (stage_law μ U k).gain_le hZ hE hA)
  intro Z E A B hZ hE hA hB
  exact le_of_tendsto_of_tendsto ((h Z A).sub (h (Z ∪ E) A)) ((h Z B).sub (h (Z ∪ E) B))
    (.of_forall fun k => (stage_law μ U k).gain_mono hZ hE hA hB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Graph.Compression

/-! Extend the quarter-power reading to the closed vacuum graph.
Both heat identities extend in norm. Its range is dense on the
full radial space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Graph

open Filter Function
open scoped InnerProductSpace Topology
open Selection.Threshold (Fiber)
open Delete.Exterior (Motion)
open ContinuousLinearMap (adjoint)
open UniqueCFT.Entropy.Kosaki.Kaplansky (graph graphMap graph_closed)

variable {P : Fiber} [CompleteSpace P.E]

variable {M : Algebra P} {Ω : P.E} {G : Motion P}

def transfer (M : Algebra P) (Ω : P.E) (G : Motion P) : space M Ω →L[ℝ] P.E :=
  (reading M Ω G).toLinearMap.extendOfNorm (probe M Ω G).toLinearMap

variable (h : Tests M Ω G) (ho : Cyclic (outside M) Ω)

include h ho

theorem Tests.apply (z : P.E) :
    transfer M Ω G (probe M Ω G z) = reading M Ω G z := by
  refine LinearMap.extendOfNorm_eq (f := (reading M Ω G).toLinearMap)
    (e := (probe M Ω G).toLinearMap) (total_probe G ho) ⟨1,fun x => ?_⟩ z
  rw [one_mul]
  exact h.bound x

theorem Tests.dense (hi : Cyclic M Ω) : DenseRange (transfer M Ω G) := by
  intro x
  refine closure_mono ?_ (total_reading G hi ho x)
  rintro _ ⟨z,rfl⟩
  exact ⟨probe M Ω G z,h.apply ho z⟩

theorem Tests.near (v : space M Ω) :
    G.H (left M Ω v) = G.terminal 1 (transfer M Ω G v) := by
  refine (total_probe G ho).induction_on v (isClosed_eq
    (G.H.continuous.comp (left M Ω).continuous)
    ((G.terminal 1).continuous.comp (transfer M Ω G).continuous)) fun z => ?_
  rw [h.apply ho,h.first]

theorem Tests.far (v : space M Ω) :
    G.H (right M Ω v) = G.terminal 1 (G.J (transfer M Ω G v)) := by
  refine (total_probe G ho).induction_on v (isClosed_eq
    (G.H.continuous.comp (right M Ω).continuous)
    ((G.terminal 1).continuous.comp (G.J.continuous.comp (transfer M Ω G).continuous))) fun z => ?_
  rw [h.apply ho,h.second]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Graph
end

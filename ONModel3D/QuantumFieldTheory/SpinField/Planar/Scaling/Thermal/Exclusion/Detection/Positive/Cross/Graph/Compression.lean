module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Graph.Disk

/-! Both vacuum coordinates are read from the orthogonal graph
projection. Only bounded maps occur in the two dense test families. -/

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

def probe (M : Algebra P) (Ω : P.E) (G : Motion P) : P.E →L[ℝ] space M Ω :=
  (adjoint (left M Ω)).comp (adjoint (G.terminal 1))

def reading (M : Algebra P) (Ω : P.E) (G : Motion P) : P.E →L[ℝ] P.E :=
  (left M Ω).comp ((adjoint (left M Ω)).comp G.H)

theorem total_left (h : Cyclic (outside M) Ω) : DenseRange (adjoint (left M Ω)) := by
  change Dense ((adjoint (left M Ω)).range : Set (space M Ω))
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff,
    ContinuousLinearMap.orthogonal_range,ContinuousLinearMap.adjoint_adjoint]
  exact LinearMap.ker_eq_bot.mpr (injective h)

theorem total_probe (G : Motion P) (h : Cyclic (outside M) Ω) :
    DenseRange (probe M Ω G) :=
  (total_left h).comp (Mixing.pull_dense (G.terminal_injective one_pos)) (adjoint _).continuous

theorem total_reading (G : Motion P) (hi : Cyclic M Ω) (ho : Cyclic (outside M) Ω) :
    DenseRange (reading M Ω G) := by
  have ht : DenseRange G.H := by
    have hu := Mixing.pull_dense G.injective
    rwa [G.symmetric] at hu
  exact (dense hi).comp ((total_left ho).comp ht (adjoint _).continuous) (left M Ω).continuous

/-- Heat identities for the two entries of the vacuum graph projection.
In modular coordinates the reading is the quarter power on the probe. -/
structure Tests (M : Algebra P) (Ω : P.E) (G : Motion P) : Prop where
  bound : ∀ z, ‖reading M Ω G z‖ ≤ ‖probe M Ω G z‖
  first : ∀ z, G.H (left M Ω (probe M Ω G z)) = G.terminal 1 (reading M Ω G z)
  second : ∀ z, G.H (right M Ω (probe M Ω G z)) = G.terminal 1 (G.J (reading M Ω G z))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Graph
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Weak.Space

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Weak

open Set

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A common weak-limit filter permits linear combinations in a
single larger record before taking the norm closure. -/
theorem close [Nonempty ι] {M : ι → Submodule ℝ E} {S : Set E}
    (hd : Directed (· ≤ ·) M) (h : ∀ j, (M j : Set E) ⊆ S) :
    ((⨆ j, M j).topologicalClosure : Set E) ⊆ closure S := by
  refine closure_mono ?_
  intro y hy
  obtain ⟨j,hj⟩ := (Submodule.mem_iSup_of_directed M hd).mp hy
  exact h j hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Weak
end

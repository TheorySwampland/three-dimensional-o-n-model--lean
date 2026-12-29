module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Finite

/-! Finite test and potential truncations, with a separate window and radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open Restart.Layer StatisticalMechanics
open Stress.Fixed.Construction.Mesh.Root.Block (width)

def crop (hk : K.push q = q) (s : ℕ) (f : regular hk) : regular hk :=
  ⟨(source hk).localize (box s) f.val,
    supported_regular hk (N := s+1) (f := (source hk).localize (cubes.box (s+1)) f.val)
      ((source hk).localize_large (show cubes.box (s+1) ⊆ cubes.box (s+1) from le_rfl) f.val)⟩

def sumAt {m : ℕ} {L : Channel (width m) A} (hk : L.push q = q) (V : Finset Site)
    (s : ℕ) (f : regular hk) : regular hk :=
  ⟨∑ j ∈ range (s+1), contribution hk V j f,
    (regular hk).sum_mem (fun j _ => contribution_regular hk V j f)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
end

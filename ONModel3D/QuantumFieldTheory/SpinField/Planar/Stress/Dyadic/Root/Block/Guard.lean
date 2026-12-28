module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Reach
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! A band of four tiles outside the unexplored region supplies the
initial roots. Reaching the target requires more than n trials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open StatisticalMechanics

namespace Block

theorem guard (n : ℕ) : Probe.Guard (interior n) (shell n) (core n) n := by
  refine ⟨Finset.disjoint_left.mpr (fun _ hv ho => (Finset.mem_sdiff.mp ho).2 hv),
    ?_,Critical.Cut.box_subset (by omega),?_⟩
  · intro v hv u hu h
    refine Finset.mem_sdiff.mpr ⟨?_,hu⟩
    have hx := Critical.mem_box_norm.mp hv
    rw [Critical.mem_box_norm]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hx ⊢
    linarith only [hx,h,norm_le_norm_sub_add u v]
  · intro u hu o ho
    have hx := Critical.mem_box_norm.mp hu
    have hy := lt_of_not_ge (mt Critical.mem_box_norm.mpr (Finset.mem_sdiff.mp ho).2)
    have hz := norm_le_norm_sub_add o u
    rw [norm_sub_rev] at hz
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hx hy
    linarith only [hx,hy,hz,Nat.cast_nonneg (α := ℝ) n]

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end

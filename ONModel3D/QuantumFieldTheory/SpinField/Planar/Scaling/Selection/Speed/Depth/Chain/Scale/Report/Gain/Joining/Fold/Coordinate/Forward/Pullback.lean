module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Forward.Pushed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Private
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Expansion

/-! Refinement of the output and input tests for the same finite channel. In particular, detector pullback tests see exactly the same push as arbitrary bounded probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Forward

open Filter Finset Reference Meet Meet.Reading
open scoped Topology Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {S R j : ℕ → ℕ}


open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {m : ℕ} {K : Channel (width m) A}


open Overlap (pushTest)

variable {n : ℕ} {T : Finset Site}

omit [MeasurableSpace A] [BorelSpace A] in
theorem push_eval (hc : Mixing.Interior K) (ht : T ⊆ box n) (f : (↥T → A) → ℝ)
    (L : Test.Dual A) :
    L ((Test.tests A).expand (K.support T) fun y => ∑ z, (K.block T y).mass z * f z) =
      Window.evaluate (combine n m) (pushTest hc n (f ∘ Reading.project ht)) L := by
  have hv := Meet.Terminal.support hc n
  have hs : K.support T ⊆ box (combine n m) := by
    intro y hy
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp hy
    exact hv (mem_biUnion.mpr ⟨i,ht hi,he⟩)
  rw [Tests.expand_refine _ hs]
  change L _ = L ((Test.tests A).expand _ _)
  apply congrArg L
  apply congrArg ((Test.tests A).expand _)
  exact funext fun x => (fine_read hv ht hs x f).symm

omit [MeasurableSpace A] [BorelSpace A] in
theorem pull_eval (hc : Mixing.Interior K) (ht : T ⊆ box n)
    (L : Test.Dual A) (x : ↥T → A) :
    (∑ y, L ((Test.tests A).word (K.support T) y) * (K.block T y).mass x) =
      Window.evaluate (combine n m)
        (pushTest hc n ((Pi.single x 1 : (↥T → A) → ℝ) ∘ Reading.project ht)) L := by
  rw [← push_eval,Tests.expand,map_sum]
  apply sum_congr rfl
  intro y _
  rw [map_smul,smul_eq_mul,mul_comm,Finset.sum_eq_single_of_mem x (mem_univ _)]
  · rw [Pi.single_eq_same,mul_one]
  intro z _ hz
  rw [Pi.single_eq_of_ne hz,mul_zero]

omit [MeasurableSpace A] [BorelSpace A] in
theorem output_eval (ht : T ⊆ box n) (L : Test.Dual A) (x : ↥T → A) :
    L ((Test.tests A).word T x) =
      Window.evaluate n ((Pi.single x 1 : (↥T → A) → ℝ) ∘ Reading.project ht) L := by
  have hx : (Test.tests A).word T x =
      (Test.tests A).expand T (Pi.single x 1) := by simp [Tests.expand,Pi.single_apply,ite_smul]
  rw [hx,Tests.expand_refine _ ht]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Forward
end

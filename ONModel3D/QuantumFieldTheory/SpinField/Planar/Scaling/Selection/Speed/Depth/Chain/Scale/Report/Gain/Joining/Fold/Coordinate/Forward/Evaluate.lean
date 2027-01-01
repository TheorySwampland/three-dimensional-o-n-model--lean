module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Forward.Pullback
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Reading

/-! At every positive degree a bounded test of the word expansion reads the corresponding signed column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Forward

open Filter Finset Reference Meet Meet.Reading Meet.Trajectory
open Meet.Posterior (Base)
open Meet.Resolvent (Sequence)
open Meet.Detection (signal)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine)
open Overlap (pushTest)
open scoped Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N k s : ℕ} {K : Channel (width m) A} {i : ℤ}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {T : Base ℕ X (Test.Dual A)}

theorem signed (T : Base ℕ X (Test.Dual A))
    (R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A)))
    (i : ℤ) (s k : ℕ) (x : X) (S : Finset Site) (f : (↥S → A) → ℝ) :
    (∑ y, f y * (Test.tests A).cylinders.words T R i S y s (k+1) (fun _ => x)) =
      Kernel.functional (layer (R s)) i (k+1) (fun _ => x) ((Test.tests A).expand S f) := by
  rw [Ancestor.expansion,signal,FormalMultilinearSeries.add_apply,_root_.add_apply,
    constFormalMultilinearSeries_apply_succ,_root_.zero_apply,zero_add]
  rfl

theorem evaluate (T : Base ℕ X (Test.Dual A))
    (R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A)))
    (i : ℤ) (s k : ℕ) (x : X) (hc : Mixing.Interior K) {S : Finset Site}
    (hS : S ⊆ box N) (f : (↥S → A) → ℝ) :
    let U := (Test.tests A).cylinders.words T R
    let P := Kernel.functional (layer (R s))
    let g := f ∘ Reading.project hS
    (∑ y, (∑ v, (K.block S y).mass v * f v) * U i (K.support S) y s (k+1) (fun _ => x)) -
      ∑ v, f v * U (i+1) S v s (k+1) (fun _ => x) =
        Window.evaluate (combine N m) (pushTest hc N g) (P i (k+1) (fun _ => x)) -
          Window.evaluate N g (P (i+1) (k+1) (fun _ => x)) := by
  dsimp only
  rw [signed,signed,push_eval hc hS,Tests.expand_refine _ hS]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Forward
end

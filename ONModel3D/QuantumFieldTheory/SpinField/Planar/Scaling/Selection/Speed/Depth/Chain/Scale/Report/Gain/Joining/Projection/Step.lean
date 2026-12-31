module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Adjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Column
import Mathlib.Tactic.Ring

/-! On the repeated alphabet the adjoint is the same block
advance used in the stationary balance equation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Recovery.Layer.Band.Tree (combine group)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped RealInnerProductSpace

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel (width m) A} {p p' : Letters A}

theorem adjoint_advance (hh : Homogeneous p) (hp : ∀ S x, 0 < entries p S x)
    (hc : Meet.Mixing.Interior K) (he : K.push p = p') (V : Hilbert p) :
    Adjoint (rule hc 0) (blockSum hh m V) (Carrier.advance hh hp he V) := by
  intro N g
  have h (y : Word A N) :
      ⟪(Hilbert.tests p').word (box N) y,Carrier.advance hh hp he V⟫ =
        ∑ x : Word A (combine N m), ⟪(Hilbert.tests p).word (box (combine N m)) x,blockSum hh m V⟫ *
          (batch (rule hc 0) (group A N m x)).mass y :=
    Passage.whole_column hc hh hp he V y
  rw [coarseTest,Meet.Reading.Tests.expand,Meet.Reading.Tests.expand,sum_inner,sum_inner]
  simp only [real_inner_smul_left,h,lifted,Law.mean,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end

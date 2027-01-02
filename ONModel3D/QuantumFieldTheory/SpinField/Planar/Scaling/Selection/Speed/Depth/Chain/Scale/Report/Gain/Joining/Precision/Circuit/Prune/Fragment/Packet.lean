module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Fragment.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Kernel.Branch

/-! The cut input is exactly the actual state on the retained interior, wrapped by a ring with the requested number of marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer.Fragment

open Critical Finset
open Network Network.Flow
open Network.Flow.Mark (Book Leg token)
open QFTInfra.Foundation (Point radius)
open Chain.Scale.Report.Gain.Joining
open Depth.Radial.Magnetic.Word
open Network.Diagram (Shape Chain Branch first last center size)
open Diagram.Forest (children subtree)
open Spherical.Mixed
open Spherical.Mixed.Interior (domain)
open scoped Classical

variable {κ : Type} {s : Shape} {F : Frame κ} {x : Diagram.Data s}
    {i : Chain s} {j : Branch s} {n : ℕ}

variable [Fintype κ] (b : Book κ) (L : Mark.Space ℝ →ₗ[ℝ] ℝ)
    (D : Module.End ℝ (κ → ℝ))

theorem interior (ha : Fit F) (h : Drawn F x) (i : Chain s) :
    Mark.Tree.Evaluates F.protect F.ratio.val (b.rule L D F.ratio (token ℝ))
      (Mark.Tree.nodes (core F x i)) (stage b F L D x i 0) := by
  have hA := one_lt_two.trans_le (Book.bound ha)
  rw [core_nodes,stage_zero]
  exact (h.copy (i := i)).evaluates (v := branch b F L D x) hA ha.ratio
    (fun j _ => (b.standard L D F.ratio x).branch hA ha.ratio j)

theorem state (ha : Fit F) (h : Drawn F x) (i : Chain s) (n : ℕ) :
    b.state L D F (clipped F x i n) = stage b F L D x i n := by
  have hv := b.evaluates L D ha (clipped_legal h i n)
  have hu := interior b L D ha h i
  cases n with
  | zero =>
    rw [clipped_zero] at hv
    exact hv.unique hu ha.one F.ratio_ge
  | succ n =>
    rw [clipped_nodes] at hv
    exact Mark.Tree.wrapped ha.one F.ratio_ge (fun _ hp => core_inside F x i n hp) hu hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer.Fragment
end

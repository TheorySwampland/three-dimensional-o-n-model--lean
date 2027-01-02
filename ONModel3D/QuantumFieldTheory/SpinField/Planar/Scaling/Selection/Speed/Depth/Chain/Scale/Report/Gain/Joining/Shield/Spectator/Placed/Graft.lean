module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Avoid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Reference

/-! For two mutually separated supports the insertion acquires no parent. Its root product multiplies the original value, even when either support is empty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed

open Network Network.Flow Finset
open QFTInfra.Foundation (Point)
open Network.Flow.Mark (Book Agrees Similar encode word)
open Network.Flow.Mark.Tree (nodes nodes_join mem_nodes Insertion exclusion free_irrefl)
open Mobius.Table (Kit)
open Critical (Spacing)
open Equator.Rigid (normalizedKernel)
open scoped Classical

variable {κ : Type} {F : Frame κ} {b : Book κ} {Δ u v : ℝ} {w z : Flow.Family}
    {k : Kit κ} {Q : FieldLaw 2}

theorem ApartFrom.graft (h : ApartFrom F w z) (ha : 1 ≤ F.protect) :
    Insertion F.protect F.ratio.val (nodes w) (nodes z) (fun _ => False) := by
  have he (i) (hi : i ∈ nodes w) (j) (hj : j ∈ nodes z) :
      Apart F.protect F.ratio.val i j := by
    obtain ⟨a,rfl⟩ := mem_nodes.mp hi
    obtain ⟨b,rfl⟩ := mem_nodes.mp hj
    exact h a b
  refine ⟨disjoint_left.mpr (fun i hi hj =>
    free_irrefl ha F.ratio_ge i (Or.inl (he i hi i hj))),
    fun i hi j hj => exclusion ha F.ratio_ge (he i hi j hj),?_⟩
  intro i hi j hj
  exact iff_false_intro (exclusion ha F.ratio_ge
    (by rw [Apart,add_comm,radius_flip]; exact he i hi j hj))

theorem ApartFrom.state [Fintype κ] (h : ApartFrom F w z) (hf : Fit F)
    (hw : Legal F.protect F.ratio.val w.2) (hz : Legal F.protect F.ratio.val z.2)
    (b : Book κ) (L : Mark.Space ℝ →ₗ[ℝ] ℝ) (D : Module.End ℝ (κ → ℝ)) :
    b.state L D F (Flow.join w z) = b.state L D F w * b.state L D F z := by
  have he := b.evaluates L D hf (Legal.join hw hz fun i j => Or.inl (h i j))
  rw [nodes_join] at he
  exact ((h.graft hf.one).graft hf.one F.ratio_ge he (b.evaluates L D hf hz)).unique
    ((b.evaluates L D hf hw).clear (fun _ _ h => h.elim) _) hf.one F.ratio_ge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end

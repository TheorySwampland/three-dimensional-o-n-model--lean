module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Panel

/-! Return the actual inside and outside at a given mark to the
complete finite endpoint lists. Empty padding and reflection weights
are exactly the ones in the same physical book. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam

open Finset Cut Network Diagram WordJet PowerSeries TrivSqZeroExt
open Network.Flow.Mark (Book)
open scoped Classical

variable {κ : Type} [Fintype κ] {s : Shape} (b : Book κ) (i : Chain s) (l : ℕ)
    (u v : Slot (Atom s) (Key s κ) → Direction)

def panelToken (p : Flow.Pattern) := ((panel i l p).map (Free.token Direction)).prod

theorem inside_state (k : κ) :
    fst (state u v (((b.scheme s).wall i l).inside k)) =
      ∑ a, C (b.ends.right k a) • panelToken i l (b.ends.inner a) := by
  have h := congrArg (register i l) (b.front_eq Direction Flow.Frame.unit k)
  rw [Book.front,map_sum,map_sum] at h
  simp_rw [map_smul,register_panel] at h
  refine Eq.trans ?_ h
  rw [Book.scheme,Cut.scheme]
  dsimp only
  rw [state_combine]
  refine sum_congr rfl fun w _ => ?_
  rw [state_word,fst_inl]
  rfl

theorem outside_state (k : κ) :
    fst (state u v (((b.scheme s).wall i l).outside k)) =
      ∑ a, C (b.ends.left k a) • panelToken i l (b.ends.outer a) := by
  have h := congrArg (register i l) (b.rear_eq Direction Flow.Frame.unit k)
  rw [Book.rear,map_sum,map_sum] at h
  simp_rw [map_smul,register_panel] at h
  refine Eq.trans ?_ h
  rw [Book.scheme,Cut.scheme]
  dsimp only
  rw [state_combine]
  refine sum_congr rfl fun w _ => ?_
  rw [state_word,fst_inl]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Template

/-! The inserted pair is ordered as the exterior template followed by
the interior template. The word under the variation is their union,
with no change to the two panels' measured labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam

open Finset Cut Network Diagram WordJet PowerSeries TrivSqZeroExt
open Network.Flow.Mark (Book)
open scoped Classical

variable {κ : Type} [Fintype κ] {s : Shape} (b : Book κ) (i : Chain s) (l : ℕ)
    (u v t : Slot (Atom s) (Key s κ) → Direction)
    (A : Program (Atom s) (Key s κ))

def cap (p : Flow.Pattern) :=
  read t (fst (state u v A) * panelToken i l p)

theorem cap_inside (k : κ) :
    read t (fst (state u v (A.mul (((b.scheme s).wall i l).inside k)))) =
      ∑ a, C (b.ends.right k a) * cap i l u v t A (b.ends.inner a) := by
  rw [state_mul,fst_mul,inside_state,mul_sum,map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_smul_comm,map_smul,smul_eq_mul,cap]

theorem cap_outside (k : κ) :
    read t (fst (state u v ((((b.scheme s).wall i l).outside k).mul A))) =
      ∑ a, C (b.ends.left k a) * cap i l u v t A (b.ends.outer a) := by
  rw [state_mul,fst_mul,outside_state,mul_comm,mul_sum,map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_smul_comm,map_smul,smul_eq_mul,cap]

theorem facing (h : Multiset (Atom s) → Direction) (a c : κ) :
    (((b.scheme s).wall i l).matrix C h) a c =
      ∑ x, ∑ y, C (b.ends.left a x) * C (b.ends.right c y) *
        h (panel i l (b.ends.outer x) + panel i l (b.ends.inner y)) := by
  let W := (b.scheme s).wall i l
  let z : Slot (Atom s) (Key s κ) → Direction := Sum.elim h (fun _ => 0)
  have hp : ((W.outside a).mul (W.inside c)).plain :=
    Program.plain.mul (fun _ => rfl) (fun _ => rfl)
  change ((W.outside a).mul (W.inside c)).mean C (fun p => z (.inl p)) = _
  rw [← Program.finish_eq hp C z,← state_finish z z,state_mul,fst_mul,
    outside_state,inside_state,sum_mul,map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum,map_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,
    panelToken,panelToken,← Multiset.prod_add,← Multiset.map_add,read_word]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam
end

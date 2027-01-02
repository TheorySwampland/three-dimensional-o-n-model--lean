module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Bound.Forest

/-! On a family with a bounded number of items, the measured state itself is unchanged by completion of the short words. The bound counts items, including a whole chain as one item. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Finset Network Network.Flow
open Flow.Mark (Book Space Leg token)
open WordJet (Direction)
open scoped Classical

variable {m n P : ℕ} {X Y : Space Direction} {O : Multiset Leg → Prop}

open Reconcile.Endpoint (length)
open Reconcile.Dynamic (dual state rule packet)
open Exterior.Measured.Restrict
variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Frame κ} {b : Book κ}
    {L L' : Space Direction →ₗ[Direction] Direction}

open Diagram (Shape Branch Data)
open Diagram.Forest (subtree children roots)
open Flow.Mark.Tree (merge item)

open Flow.Mark.Tree (items data nodes item_injective items_draw item_product build_draw mem_items)
variable {v : Flow.Family}

set_option maxHeartbeats 1700000 in
theorem bounded_state (he : F.ends = b.ends) (hf : Fit F)
    (hv : Legal F.protect F.ratio.val v.2) (ha : Agrees L L' O P)
    (hP : (v.1+2)*(1+length F) ≤ P) :
    state b L' (dual b L') F v = state b L (dual b L) F v ∧
      Supported (Mixed (fun _ => False) (v.1*(1+length F))) (state b L (dual b L) F v) := by
  have hi := item_injective hf.one F.ratio_ge hv
  have hd : Diagram.Valid F.protect F.ratio.val (Flow.Mark.Tree.data v) :=
    Flow.valid_draw hf.one F.ratio_ge hf.ratio (fun _ => rfl) hv
  have heq : Diagram.endpoints (Flow.form (Flow.kinds v)) = v.1 := Flow.endpoints_form _
  have hh := Reconcile.Dynamic.evaluates b L (dual b L) hf hv
  rw [← items_draw] at hh
  obtain ⟨f,hf₀,hf₁⟩ := hh
  let u := fun i => f (item (Flow.Mark.Tree.data v) i)
  have hu (i) : u i = rule b L (dual b L) F.ratio (item (Flow.Mark.Tree.data v) i)
      (merge F.protect F.ratio.val (Flow.Mark.Tree.data v) u (some i)) := by
    have hv₀ := hf₀ (item (Flow.Mark.Tree.data v) i) (mem_items.mpr ⟨i,rfl⟩)
    exact hv₀.trans (congrArg _
      (item_product hi (v := u) (w := f) (fun _ => rfl) (some i)))
  have hr := hf₁.trans (item_product hi (v := u) (w := f) (fun _ => rfl) none)
  have hs := Bound.forest he hf hd hu
  rw [heq] at hs
  rw [hr]
  refine ⟨?_,hs.mixed _⟩
  have hw := build_draw hf.one F.ratio_ge hv (Bound.stable he hf hd hu ha (by rwa [heq]))
  exact (Reconcile.Dynamic.evaluates b L' (dual b L') hf hv).unique hw hf.one F.ratio_ge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end

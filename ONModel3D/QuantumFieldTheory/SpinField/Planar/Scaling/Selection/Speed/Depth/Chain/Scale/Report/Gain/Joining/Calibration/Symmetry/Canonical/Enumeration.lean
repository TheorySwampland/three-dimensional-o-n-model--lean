module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Push

/-! Enumerating the same legal graph in a different order changes
neither the intrinsic price nor any of its observed nodes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Canonical

open Network Network.Flow Finset
open Slot (Local)
open Mark.Tree (nodes)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u : ℝ} (w : Local F u)

abbrev Order (w : Local F u) := Equiv.Perm (Fin w.val.1)

def reorder (e : Order w) : Local F u :=
  ⟨⟨w.val.1,w.val.2 ∘ e⟩,w.property.1.comp e.injective,
    fun i => w.property.2.1 (e i),fun i => w.property.2.2 (e i)⟩

theorem reorder_nodes (e : Order w) : nodes (reorder w e).val = nodes w.val := by
  ext i
  simp only [Mark.Tree.mem_nodes,reorder,Function.comp_apply]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨e j,hj⟩
  rintro ⟨j,hj⟩
  obtain ⟨k,rfl⟩ := e.surjective j
  exact ⟨k,hj⟩

theorem reorder_price (η : ℝ) (e : Order w) :
    Slot.price F η (reorder w e).val = Slot.price F η w.val := by
  have hn : count (reorder w e).val.2 = count w.val.2 :=
    Equiv.sum_comp e (fun i => (w.val.2 i).marks)
  have hb (t : ℝ) : Volume.balls (fun i => ((reorder w e).val.2 i).center)
      (fun i => ((reorder w e).val.2 i).first) t =
      Volume.balls (fun i => (w.val.2 i).center) (fun i => (w.val.2 i).first) t := by
    ext x
    simp only [Volume.balls,Set.mem_iUnion,Set.mem_ofPred_eq,reorder,Function.comp_apply]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨e j,hj⟩
    rintro ⟨j,hj⟩
    obtain ⟨k,rfl⟩ := e.surjective j
    exact ⟨k,hj⟩
  simp only [Slot.price,Slot.size,hn,gaps,Volume.omega,Volume.density,Volume.mass,hb]
  rfl

theorem nodes_card (hA : 1 ≤ F.protect) : (nodes w.val).card = w.val.1 := by
  rw [nodes,card_image_of_injective _ (Mark.Tree.injective hA F.ratio_ge w.property.1),
    card_univ,Fintype.card_fin]

theorem equivalent (hA : 1 ≤ F.protect) (b : Local F u) (he : nodes w.val = nodes b.val) :
    ∃ e : Order w, reorder w e = b := by
  have hn := (nodes_card w hA).symm.trans ((congrArg card he).trans (nodes_card b hA))
  obtain ⟨⟨m,x⟩,hx⟩ := w
  obtain ⟨⟨n,y⟩,hy⟩ := b
  change m = n at hn
  subst n
  have hs (i : Fin m) : ∃ j, x j = y i :=
    Mark.Tree.mem_nodes.mp (he.symm ▸ (show y i ∈ nodes ⟨m,y⟩ from Mark.Tree.mem_nodes.mpr ⟨i,rfl⟩))
  choose f hf using hs
  have hinj : Function.Injective f := fun i j hij =>
    Mark.Tree.injective (w := ⟨m,y⟩) hA F.ratio_ge hy.1
      ((hf i).symm.trans ((congrArg x hij).trans (hf j)))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj),
    Subtype.ext (Sigma.ext rfl (heq_of_eq (funext hf)))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Canonical
end

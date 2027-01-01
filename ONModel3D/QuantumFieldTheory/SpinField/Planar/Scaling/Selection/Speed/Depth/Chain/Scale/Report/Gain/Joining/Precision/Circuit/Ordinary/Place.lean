module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Physical

/-! The ordinary singleton plate is exactly the scaled local measure at the prescribed lattice site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Ordinary

open Network Network.Flow Finset Acceleration Calibration
open Letter.Period.Magnetic
open Slot (Room Mass Local point)
open Support (Space Fiber Layout)
open Initial (Tested)
open Cluster (Scheme)
open Parent (Length Entries)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Classical

variable {κ : Type} {F : Frame κ} {η : Wide} {u r H δ γ t : ℝ} {m n : ℕ}
    (g : Scheme F u r H δ m n) (l : Length F u r δ) (h : Room F u η γ) (z : Site)

local notation "v" => r*(1/2+δ)
set_option maxHeartbeats 1200000

def plate (η : Wide) (x : Mass F u) : Space F (r*u) r {z} :=
  (Raise.ordinary g l.small l.lattice {z}).product η g.protect g.small
    (fun _ => Support.toSingle r x)

def includeSite : Space F (r*u) r {z} →L[ℝ] Space F (v) r {z} :=
  Start.includeCell F r (Raise.narrow g) (Finset.Subset.refl _)

theorem placement {k : ℕ} (L : Layout F u (r*u) r r (fun _ : Fin k => {0}) {z})
    (hk : k = 1) (hc : ∀ i, L.center i = r • embed z)
    (he : ∀ i, L.scale i = l.down.factor) (x : Mass F u) :
    includeSite g z (L.product η g.protect g.small (fun _ => Support.toSingle r x)) =
      Parent.place r z (Parent.narrow l h x) := by
  subst k
  let Q := L.product η g.protect g.small
  let Y := fun _ : Fin 1 => Support.toSingle r x
  let Z := Q.toContinuousLinearMap Y 0
  have hz (a) : Z a = Q (fun _ => a) := by
    unfold Z
    rw [ContinuousMultilinearMap.toContinuousLinearMap_apply]
    exact congrArg Q (funext fun i => by rw [Subsingleton.elim i 0,Function.update_self])
  apply N.ext
  intro p
  let T := (N.eval (Fiber F (v) r {z})).flip p
  have ht : Tested T := ⟨_,fun _ => rfl⟩
  have hv : Tested (T.comp (includeSite g z)) := Turn.tested_reindex _ _ ht
  have ha := Turn.tested_slot L η g.protect g.small hv Y 0
  have ha' : Tested (((T.comp (includeSite g z)).comp Z).comp (Support.toSingle r)) :=
    Turn.tested_reindex _ _ ha
  have hb : Tested (T.comp (Parent.place r z)) :=
    Turn.tested_reindex _ _ (Turn.tested_reindex _ _ ht)
  change T (includeSite g z (Q (fun _ => Support.toSingle r x))) = T (Parent.place r z (Parent.narrow l h x))
  rw [← hz]
  refine congrFun (ha'.ext_point η (l.down.tested η h.fit.one h.upper hb) ?_) x
  intro w
  change T (includeSite g z (Z (Support.toSingle r (Slot.point η w)))) =
    T (Parent.place r z (Parent.narrow l h (Slot.point η w)))
  rw [hz,Turn.single_point]
  unfold Q includeSite Parent.place Parent.narrow
  rw [L.product_point,Start.includeCell_point,Parent.Zoom.move_point,
    ContinuousLinearMap.comp_apply,Turn.single_point,Start.move_point]
  refine congrArg (fun q => T (Support.point η q)) (Subtype.ext ?_)
  change Placement.stack (L.family (fun _ => Support.single r w)) =
    Placement.translate (r • embed z) (Slot.shrinkBy l.down.factor w.val)
  rw [Support.stack_one,Layout.family,hc,he]
  rfl

theorem include_plate (x : Mass F u) :
    includeSite g z (plate g l z η x) = Parent.place r z (Parent.narrow l h x) := by
  refine placement g l h z (Raise.ordinary g l.small l.lattice {z}) (card_singleton _)
    (fun i => ?_) (fun i => Subtype.ext l.spacing) x
  exact congrArg (fun y => r • embed y)
    (mem_singleton.mp ((({z} : Finset Site).equivFin.symm i).property))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Ordinary
end

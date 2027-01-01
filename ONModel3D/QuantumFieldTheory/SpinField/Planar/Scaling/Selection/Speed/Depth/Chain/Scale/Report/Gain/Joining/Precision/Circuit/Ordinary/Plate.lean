module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Ordinary.Place

/-! The ordinary placement is separately tested and sends every local atom to its actual translated and shrunk family. -/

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

variable (η : Wide)

def pointAt (x : Slot.Local F u) : Fiber F (r*u) r {z} :=
  (Raise.ordinary g l.small l.lattice {z}).assemble (fun _ => Support.single r x)

theorem plate_point (x : Slot.Local F u) :
    plate g l z η (Slot.point η x) = Support.point η (pointAt g l z x) := by
  simp only [plate,Turn.single_point,Layout.product_point]
  rfl


theorem one_family {k : ℕ} (L : Layout F u (r*u) r r (fun _ : Fin k => {0}) {z})
    (hk : k = 1) (hc : ∀ i, L.center i = r • embed z)
    (hs : ∀ i, L.scale i = ⟨r,g.geometry.step⟩) (x : Slot.Local F u) :
    Placement.stack (L.family (fun _ => Support.single r x)) =
      Placement.place (r • embed z) (⟨r,g.geometry.step⟩) x.val := by
  subst k
  rw [Support.stack_one,Layout.family,hc,hs]
  rfl

theorem point_family (x : Slot.Local F u) :
    (pointAt g l z x).val = Placement.place (r • embed z) (⟨r,g.geometry.step⟩) x.val := by
  let L := Raise.ordinary g l.small l.lattice {z}
  have hc (i) : L.center i = r • embed z :=
    congrArg (fun y => r • embed y) (mem_singleton.mp ((({z} : Finset Site).equivFin.symm i).property))
  exact one_family g z L (card_singleton _) hc (fun _ => rfl) x

theorem tested_single {k : ℕ} (L : Layout F u (r*u) r r (fun _ : Fin k => {0}) {z})
    (hk : k = 1) {T : Space F (r*u) r {z} →L[ℝ] ℝ} (ht : Tested T) :
    Tested (fun x : Mass F u => T (L.product η g.protect g.small (fun _ => Support.toSingle r x))) := by
  subst k
  let Q := L.product η g.protect g.small
  let Z := Q.toContinuousLinearMap 0 0
  have hz (a) : Z a = Q (fun _ => a) := by
    unfold Z
    rw [ContinuousMultilinearMap.toContinuousLinearMap_apply]
    exact congrArg Q (funext fun i => by rw [Subsingleton.elim i 0,Function.update_self])
  have he : Tested ((T.comp Z).comp (Support.toSingle r)) :=
    Turn.tested_reindex _ _ (Turn.tested_slot L η g.protect g.small ht 0 0)
  obtain ⟨f,hf⟩ := he
  refine ⟨f,fun x => ?_⟩
  exact (congrArg T (hz (Support.toSingle r x)).symm).trans (hf x)

theorem tested_plate {T : Space F (r*u) r {z} →L[ℝ] ℝ} (ht : Tested T) :
    Tested (fun x => T (plate g l z η x)) :=
  tested_single g z η _ (card_singleton _) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Ordinary
end

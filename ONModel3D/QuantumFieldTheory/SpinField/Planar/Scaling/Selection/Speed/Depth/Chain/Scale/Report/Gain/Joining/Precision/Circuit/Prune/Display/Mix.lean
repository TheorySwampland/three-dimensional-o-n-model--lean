module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Display.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Display.Reprice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Realized

/-! The old weak slot with its true letter equals a single strong input at that slot's original physical price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Display

open Finset Network Network.Flow Acceleration Calibration
open Letter.Period.Magnetic
open Initial (Tested)
open Initial.Place (act compose)
open Letter.Period.Magnetic.Recovery (reprice reprice_point reprice_tested)
open Letter.Period.Magnetic.Recovery.Seed (act_compose)
open Report (tile tile_zero)
open Function (update update_self update_of_ne update_eq_self)
open Support (Space Fiber)
open Slot (Mass Local)
open Mark.Tree (nodes)
open Critical (Spacing)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Circuit.Action (Port moved)
open Exterior (Reading)
open scoped Classical

variable {κ ι α : Type} {F : Frame κ} {u v r H δ : ℝ} {m n : ℕ} {B : Finset Site}
    (g : Cluster.Scheme F u r H δ m n) {η θ : Wide}
    {D : ι → Route} {G : Finset ι}
local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1200000
variable [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (π : α ↪ ι) {x : α → Site} (hx : ∀ i, (D (π i)).kind = .letter (x i))
    (hw : η.val ≤ θ.val) (z : Sample F u (r*(1/2+δ)) r D)
    {a : Input F u (r*(1/2+δ)) r D → Space F (r*(1/2+δ)) r B}
    {Q : Space F (r*(1/2+δ)) r B →L[ℝ] ℝ}
local notation "W₀" => reprice (F := F) (le_refl u) hw

def blend (w : α → Mass F u) : Input F u (v₀) r D :=
  adjoin π (insertions η z) (fun j => localMass (hx j) (v₀) r (W₀ (w j)))

def atoms (y : α → Slot.Local F u) : Sample F u (v₀) r D :=
  adjoin π z (fun j => localAtom (hx j) (v₀) r (y j))

omit [Fintype ι] [DecidableEq ι] [DecidableEq α] in
theorem blend_at (y : α → Slot.Local F u) :
    blend π hx hw z (Slot.point θ ∘ y) = insertions η (atoms π hx z y) := by
  funext i
  by_cases hi : ∃ j, π j = i
  · obtain ⟨j,rfl⟩ := hi
    rw [blend,adjoin_at,insertions,atoms,adjoin_at,Function.comp_apply,local_point]
  rw [blend,adjoin_off _ _ _ i hi,insertions,insertions,atoms,adjoin_off _ _ _ i hi]

omit [Fintype ι] in
theorem blend_update (w : α → Mass F u) (j : α) (y : Mass F u) :
    blend π hx hw z (update w j y) =
      update (blend π hx hw z w) (π j) (localMass (hx j) (v₀) r (W₀ y)) := by
  rw [blend,blend,← adjoin_update]
  refine congrArg (adjoin π (insertions η z)) (funext fun i => ?_)
  by_cases hi : i = j
  · subst i; rw [update_self,update_self]
  rw [update_of_ne hi,update_of_ne hi]

def reader (Q : Space F (v₀) r B →L[ℝ] ℝ)
    (a : Input F u (v₀) r D → Space F (v₀) r B)
    (w : α → Mass F u) := Q (a (blend π hx hw z w))

theorem tested (ha : Realized g η D a) (hq : Tested Q)
    (w : α → Mass F u) (i : α) :
    Tested (fun x => reader π hx hw z Q a (update w i x)) := by
  simp only [reader,blend_update]
  exact local_tested (hx i) hw (ha.test hq _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Display
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Display.Scale

/-! Read a free letter at its original width even after it has been stored in the weak table of the graph. -/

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
variable {a : Route} {x : Site}
    (h : a.kind = .letter x) (hw : η.val ≤ θ.val)

def localAtom (v r : ℝ) (z : Slot.Local F u) : Atom F u v r a := by
  rcases a with ⟨p,k⟩
  change p = .letter x at h
  subst p
  exact z

def localMass (v r : ℝ) (z : Mass F u) : N (Atom F u v r a) := by
  rcases a with ⟨p,k⟩
  change p = .letter x at h
  subst p
  exact z

theorem local_heq (v r : ℝ) (z : Mass F u) : HEq (localMass h v r z) z := by
  rcases a with ⟨p,k⟩
  change p = .letter x at h
  subst p
  rfl

theorem local_at (z : Slot.Local F u) :
    spot g a (localAtom h (v₀) r z) =
      (nodes z.val).image (act (frame g x a.depth)) := by
  rcases a with ⟨p,k⟩
  change p = .letter x at h
  subst p
  exact letter g x k z

theorem local_point (v r : ℝ) (z : Slot.Local F u) :
    localMass h v r (reprice (le_refl u) hw (Slot.point θ z)) =
      atom η a (localAtom h v r z) := by
  rcases a with ⟨p,k⟩
  change p = .letter x at h
  subst p
  rw [reprice_point]
  rfl

theorem local_tested {f : N (Atom F u v r a) → ℝ} (hf : Tested f) :
    Tested (fun y : Mass F u => f (localMass h v r (reprice (le_refl u) hw y))) := by
  rcases a with ⟨p,k⟩
  change p = .letter x at h
  subst p
  obtain ⟨L,hL⟩ := hf
  obtain ⟨q,hq⟩ := reprice_tested (le_refl u) hw (F := F) L
  exact ⟨q,fun y => (hL _).trans (hq y)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Display
end

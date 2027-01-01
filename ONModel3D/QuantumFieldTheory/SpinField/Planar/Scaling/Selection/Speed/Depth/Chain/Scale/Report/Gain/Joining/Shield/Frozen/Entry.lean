module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Stable

/-! Reconstruct the isolated lift from the actual singleton graph in the fine row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen

open Finset Network Network.Flow Acceleration
open Support (Space Fiber)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Function (update)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ}
    {X Z : Finset Site} {D V T : Finset (Finset Site)}

open Acceleration.Register (Isolated anchor)
open Acceleration.Cluster (castMap)
open Slot (Mass)

variable {m : ℕ} {H q : ℝ} {i : Site} {P : Mass F u →L[ℝ] Mass F u}

def returnAt (F : Frame κ) (u r : ℝ) (e : X = {i}) :
    Space F u r X →L[ℝ] Mass F u :=
  (Bundle.home i).comp (castMap e (ContinuousLinearMap.id ℝ _))

theorem return_line (e : X = {i}) (x : Bundle.Activity F u r) (q : ℝ) :
    returnAt F u r e (line q x X) = x.1 i := by
  subst X
  change Bundle.home i (Bundle.view F u r (q^2) {i} x) = _
  rw [Bundle.view_singleton,Bundle.singleton_apply,Bundle.home_move,Support.toSlot_single]

theorem at_anchor (h : X.card = 1) : X = {anchor X} := by
  obtain ⟨i,rfl⟩ := card_eq_one.mp h
  rw [Register.anchor_singleton]

def adapt (P : Mass F u →L[ℝ] Mass F u) (r : ℝ)
    (m : ℕ) (H : ℝ) (D : Finset (Finset Site)) (X : Finset Site) :
    Space F u r X →L[ℝ] Space F u r (Register.source m H D X) :=
  if h : Isolated m H D X then
    castMap (show {0} = Register.source m H D X by rw [Register.source,ite_eq_left h])
      ((Support.toSingle r).comp (P.comp (returnAt F u r (at_anchor h.1))))
  else
    castMap (show X = Register.source m H D X by rw [Register.source,ite_eq_right h])
      (ContinuousLinearMap.id ℝ _)

theorem Stable.adapt (hP : Stable P) :
    Stable (Frozen.adapt P r m H D X) := by
  unfold Frozen.adapt
  split
  · exact ((stable_reindex _ _).comp (hP.comp
      ((stable_reindex _ _).comp (stable_id.cast _)))).cast _
  exact stable_id.cast _

theorem cast_apply {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : X = Z) (L : G →L[ℝ] Space F u r X) (x : G) :
    castMap e L x = cast (congrArg (Space F u r) e) (L x) := by
  subst Z
  rfl

theorem adapt_line (P : Mass F u →L[ℝ] Mass F u) (x : Bundle.Activity F u r) :
    adapt P r m H D X (line q x X) =
      Acceleration.Cluster.entry F u r q m H D X (Bundle.duplicate F u r P x) := by
  rw [adapt,Acceleration.Cluster.entry,Bundle.duplicate_apply]
  split
  · rw [cast_apply,cast_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,return_line]
    rfl
  rw [cast_apply,cast_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen
end

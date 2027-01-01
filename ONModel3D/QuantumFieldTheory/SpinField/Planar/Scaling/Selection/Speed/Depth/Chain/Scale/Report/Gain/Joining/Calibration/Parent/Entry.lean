module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Recenter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Singleton
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast.Domain

/-! Read a labelled singleton at the origin of its own cell. The
cost is unchanged by the one-letter identification and does not
increase under recentering. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Finset Network Network.Flow
open Slot (Mass)
open Acceleration
open Precision.Activity (size single)
open scoped Classical

variable {κ A : Type} {F : Frame κ} {u r q t : ℝ}

abbrev Entries (A : Type) (F : Frame κ) (u r : ℝ) :=
  ∀ X : Finset Site, Precision.Activity A (Support.Space F u r X) X

def cell (d : Entries A F u r) (x : Site) (a : A) :=
  Bundle.home x (d {x} (fun _ => a))

def place (r : ℝ) (x : Site) : Mass F u →L[ℝ] Support.Space F u r {x} :=
  (Start.move F u r x).comp (Support.toSingle r)

theorem home_place (x : Site) (v : Mass F u) : Bundle.home x (place r x v) = v := by
  rw [place,ContinuousLinearMap.comp_apply,Bundle.home_move,Support.toSlot_single]

theorem place_norm (x : Site) (v : Mass F u) : ‖place r x v‖ ≤ ‖v‖ :=
  (Letter.Period.Magnetic.N.reindex_bound _ _ _).trans (Letter.Period.Magnetic.N.reindex_bound _ _ _)

variable [Fintype A] (d : Entries A F u r) (x : Site)

theorem cell_sum : ∑ a, cell d x a = Bundle.home x (∑ c, d {x} c) := by
  rw [map_sum]
  exact Fintype.sum_equiv (Equiv.funUnique _ _).symm _ _ fun _ => rfl

theorem cell_total {B : Bundle.Activity F u r}
    (hs : ∑ c, d {x} c = Bundle.view F u r q {x} B) :
    ∑ a, cell d x a = B.1 x := by
  rw [cell_sum,hs,Bundle.view_singleton,Bundle.singleton_apply,Bundle.home_move,Support.toSlot_single]

theorem cell_cost : size (cell d x) ≤ size (d {x}) := by
  unfold size
  refine le_trans ?_ (Equiv.sum_comp (Equiv.funUnique _ _).symm (fun c => ‖d {x} c‖)).le
  exact sum_le_sum fun a _ =>
    ((Bundle.home x).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (Bundle.home_norm _))

theorem cell_le {D : Finset (Finset Site)} (hv : Precision.Fast.On q D d t)
    (hx : {x} ∈ D) : size (cell d x) ≤ t :=
  (cell_cost d x).trans (by simpa only [Precision.Fast.weighted,card_singleton,Nat.sub_self,
    pow_zero,one_mul] using hv _ hx)

theorem place_cost (x : Site) (d : A → Mass F u) :
    size (single x (place r x ∘ d)) ≤ size d := by
  unfold size
  refine (Fintype.sum_equiv (Equiv.funUnique _ _) _ (fun a => ‖place r x (d a)‖) (fun _ => rfl)).le.trans ?_
  exact sum_le_sum fun _ _ => place_norm x _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end

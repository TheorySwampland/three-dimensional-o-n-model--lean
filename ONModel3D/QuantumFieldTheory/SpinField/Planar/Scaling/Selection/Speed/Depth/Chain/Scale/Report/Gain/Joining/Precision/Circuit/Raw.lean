module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Places
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Entry

/-! Dilation of the same mixed child record at any parent cover containing the chosen titles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Cluster (Scheme)
open Acceleration.Register (Geometry Packet size)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic (N)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r H δ q K : ℝ}
    {a m : ℕ} {X Y Z : Finset Site} {D S V : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide)

open Turn
open Draw (Mark output)
open Register (support width_real)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Slot (Mass)
open Raise (shrinkCost Covered Record)
open scoped Classical
variable {B M : Finset Site} {w : Mark D}
open Calibration.Parent (Entries)
open Raise (active idle)
variable {A : Type} [Fintype A] (h : Packet H V) (ht : 1/2+δ+u ≤ 1)
    (hd : Disjoint (support V) B) (hr : r ≤ 1) (hp : ∃ p : ℤ, r = F.period^p)
    (hy : Fits m u r δ Y V) (hb : Covered m Y B)
    (d : Entries A F (r*(1/2+δ)) r) (U : A → Mass F u)
local notation "u₁" => r*(1/2+δ)

def squeeze : Space F (u₁) r (support V ∪ B) →L[ℝ] Space F (u₁) r Y :=
  (place g hy hb).product η g.protect (g.room.trans_lt g.small) |>.toContinuousLinearMap 0 0

theorem squeeze_apply (P : Space F (u₁) r (support V ∪ B)) :
    squeeze g η hy hb P =
      (place g hy hb).product η g.protect (g.room.trans_lt g.small) (fun _ => P) := by
  rw [squeeze,ContinuousMultilinearMap.toContinuousLinearMap_apply]
  congr 1
  funext i
  rw [Subsingleton.elim i 0,Function.update_self]

theorem squeeze_bound (P : Space F (u₁) r (support V ∪ B)) :
    ‖squeeze g η hy hb P‖ ≤ (place g hy hb).cost η.val * ‖P‖ := by
  rw [squeeze_apply]
  simpa only [Fin.prod_univ_one] using ((place g hy hb).product_bound η g.protect
    (g.room.trans_lt g.small) (fun _ => P))

def raw (x : Record A h B) :=
  squeeze g η hy hb (Raise.attach g η ht hd
    (N.product (active g η h d x.1) (idle g η hr hp U B x.2)))

theorem raw_total :
    ∑ x, raw g η h ht hd hr hp hy hb d U x =
      squeeze g η hy hb (Raise.attach g η ht hd
        (N.product (∑ x, active g η h d x) (∑ x, idle g η hr hp U B x))) := by
  unfold raw Record
  rw [Fintype.sum_prod_type]
  simp only [map_sum,_root_.sum_apply]
  exact sum_comm

omit [Fintype A] in
theorem raw_first (hY : Register.output m V ⊆ Y) :
    raw g η h ht hd hr hp hy hb d U = Raise.raw g η h ht hd hr hp hY hb d U := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Child

/-! Build the actual mixed child diagram at each pair of label records and take its parent dilation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Cluster (Scheme)
open Acceleration.Register (Geometry Packet output size)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic (N)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r H δ q K : ℝ}
    {a m : ℕ} {X Y Z : Finset Site} {D S V : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Register (support width_real)
open Critical (Spacing)
open Acceleration.Support (Layout)
variable (h : Packet H D)
local notation "v" => r*(1/2+δ)
open Slot (Mass)
open UniqueCFT.Report (Law)
variable {A : Type} [Fintype A] {B : Finset Site}
    (ht : 1/2+δ+u ≤ 1) (hd : Disjoint (Register.support D) B)
    (hr : r ≤ 1) (hp : ∃ p : ℤ, r = F.period^p)
    (hY : output m D ⊆ Y) (hB : Covered m Y B)
    (d : ∀ X : Finset Site, Activity A (Space F (r*(1/2+δ)) r X) X)
    (U : A → Mass F u)

def carry : Space F (v) r (Register.support D ∪ B) →L[ℝ] Space F (v) r Y :=
  (whole g h hY hB).product η g.protect (g.room.trans_lt g.small) |>.toContinuousLinearMap 0 0

theorem carry_apply (P : Space F (v) r (Register.support D ∪ B)) :
    carry g η h hY hB P =
      (whole g h hY hB).product η g.protect (g.room.trans_lt g.small) (fun _ => P) := by
  rw [carry,ContinuousMultilinearMap.toContinuousLinearMap_apply]
  congr 1
  funext i
  rw [Subsingleton.elim i 0,Function.update_self]

theorem carry_bound (P : Space F (v) r (Register.support D ∪ B)) :
    ‖carry g η h hY hB P‖ ≤ (whole g h hY hB).cost η.val * ‖P‖ := by
  rw [carry_apply]
  simpa only [Fin.prod_univ_one] using ((whole g h hY hB).product_bound η g.protect
    (g.room.trans_lt g.small) (fun _ => P))

abbrev Record (A : Type) (h : Packet H D) (B : Finset Site) :=
  Touched A h × (Fin B.card → A)

def raw (x : Record A h B) :=
  carry g η h hY hB (attach g η ht hd
    (N.product (active g η h d x.1) (idle g η hr hp U B x.2)))

theorem raw_total :
    ∑ x, raw g η h ht hd hr hp hY hB d U x =
      carry g η h hY hB (attach g η ht hd
        (N.product (∑ x, active g η h d x) (∑ x, idle g η hr hp U B x))) := by
  unfold raw Record
  rw [Fintype.sum_prod_type]
  simp only [map_sum,_root_.sum_apply]
  exact sum_comm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end

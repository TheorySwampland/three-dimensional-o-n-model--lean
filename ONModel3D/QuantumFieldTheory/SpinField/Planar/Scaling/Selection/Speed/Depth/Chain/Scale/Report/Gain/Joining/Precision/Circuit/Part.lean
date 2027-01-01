module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Choices

/-! Read a marked unlabelled term before extension and bound it from the same local catalogue. -/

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
open Raise (Tracks)
variable {A : Type} [Fintype A] {t T : ℝ}
    {d : Entries A F (r*(1/2+δ)) r} {x : Bundle.Pair F u r}

def part (q : ℝ) (x : Bundle.Pair F u r) (hc : Draw.Cluster m H w) (he : output m w = Y) :
    Space F (r*(1/2+δ)) r Y :=
  (Draw.placementAt g hc.1 w he).product η g.protect g.small
    (fun i => Cluster.entry F u r q m H D (Cluster.site hc.1 i) x)

theorem part_eq (q : ℝ) (x : Bundle.Pair F u r) (hc : Draw.Cluster m H w)
    (h : Register.Cluster m H D) (he : output m w = Y) (hh : Register.output m D = Y) :
    part g η q x hc he = Raise.part g η q x h hh := by
  cases hh
  rfl

theorem part_small (h : Tracks g d x S q T) (hc : Draw.Cluster m H w) (hd : D ⊆ S)
    (hq : 0 < q) (ha : Fast.On q S d t) :
    ‖part g η q x hc rfl‖ ≤
      Cluster.price q (Cluster.overhead F η a m * T) (size D) D.card * t^D.card := by
  let L := Draw.placement g hc.1 w
  let f := fun i => Cluster.entry F u r q m H D (Cluster.site hc.1 i) x
  let e := fun i => Activity.size (d (Cluster.site hc.1 i))
  have hs := Draw.positive_size hc
  have he (i) : ‖f i‖ ≤ T * e i := h.entry_cost (hd (hc.1.enumerate i).property) D
  have hh : (∏ i, ‖f i‖) ≤ T^(size D) * (((q^2)^(size D-D.card))⁻¹ * t^D.card) := by
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => he i)).trans ?_
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    exact mul_le_mul (pow_le_pow_right₀ h.one (Cluster.size_lower hc.1))
      (Raise.cost_product hc.1 d hq ha hd)
      (prod_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
      (pow_nonneg (zero_le_one.trans h.one) _)
  change ‖L.product η g.protect g.small f‖ ≤ _
  refine (L.product_bound η g.protect g.small f).trans
    ((mul_le_mul (Draw.placement_bound g η hc.1 w hs) hh (prod_nonneg fun _ _ => norm_nonneg _)
      (pow_nonneg (zero_le_one.trans (Cluster.overhead_one ..)) _)).trans_eq ?_)
  rw [Cluster.price,mul_pow (Cluster.overhead F η a m)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end

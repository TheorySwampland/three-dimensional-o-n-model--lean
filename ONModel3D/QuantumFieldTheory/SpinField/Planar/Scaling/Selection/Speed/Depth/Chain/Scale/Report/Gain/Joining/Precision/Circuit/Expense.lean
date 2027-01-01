module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Vacancy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Bound

/-! Estimate the active and stationary records using their chosen common parent cover. -/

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
open Raise (fee absorb)
variable {t : ℝ} (hc : Draw.Cluster m H w) (hv : Vacancy m M w V)

theorem expense :
    Activity.size (raw g η h ht hd hr hp hy hb d U) ≤
      (Real.exp η.val * shrinkCost F η (width m:ℝ)⁻¹ ^ (support V ∪ B).card) *
      ((Real.exp η.val * ∏ i, Activity.size (d (Cluster.site h i))) *
        (Real.exp η.val * (shrinkCost F η r * Activity.size U)^B.card)) := by
  have he : Activity.size (raw g η h ht hd hr hp hy hb d U) ≤
      (place g hy hb).cost η.val *
        (Activity.size (active g η h d) * Activity.size (idle g η hr hp U B)) := by
    refine (sum_le_sum (s := univ) fun (x : Record A h B) _ => (squeeze_bound g η hy hb _).trans
      (mul_le_mul_of_nonneg_left (Raise.attach_bound g η ht hd (active g η h d x.1)
        (idle g η hr hp U B x.2)) ((place g hy hb).cost_pos _).le)).trans_eq ?_
    rw [← mul_sum,Fintype.sum_prod_type]
    simp only [Activity.size,sum_mul,mul_sum]
    exact sum_comm
  rw [← place_cost g η hy hb]
  exact he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (Raise.active_cost g η h d) (Raise.idle_cost g η hr hp U)
      (sum_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg (Real.exp_pos _).le (prod_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)))
    ((place g hy hb).cost_pos _).le)

theorem budget (hB : Covered m (output m w) B) (hS : D ⊆ S)
    (hq : 0 < q) (ha : Fast.On q S d t) (hu : Activity.size U ≤ K) :
    Activity.size (raw g η (hc.1.mono hv.1) ht hd hr hp
      (places g hc.1 hv.1 w) hB d U) ≤
      Cluster.price q (fee F η r K m) (size D) D.card * t^V.card := by
  let hV := hc.1.mono hv.1
  have hw : 0 ≤ shrinkCost F η (width m:ℝ)⁻¹ :=
    (Real.rpow_pos_of_pos (inv_pos.mpr (width_real m)) _).le
  have hs : 0 ≤ shrinkCost F η r := (Real.rpow_pos_of_pos g.geometry.step _).le
  have he : (support V ∪ B).card ≤ size D + B.card := by
    refine (card_union_le ..).trans (Nat.add_le_add ?_ le_rfl)
    rw [← hc.1.support_card]
    exact card_le_card (fun x hx => by
      obtain ⟨X,hX,hx⟩ := Register.mem_support.mp hx
      exact Register.mem_support.mpr ⟨X,hv.1 hX,hx⟩)
  have hb' : B.card ≤ (box m).card * size D := by
    have hs' := Draw.output_card w hc.1 g.nonneg g.large
    have hd' := Cluster.size_lower hc.1
    rw [mul_comm]
    exact hB.count.trans (Nat.mul_le_mul_right _ (by omega))
  rw [Cluster.price,mul_assoc,← hv.excess]
  exact (expense g η hV ht hd hr hp (places g hc.1 hv.1 w) hB d U).trans
    (absorb (Real.one_le_exp_iff.mpr η.nonneg) hw (mul_nonneg hs
      (sum_nonneg fun _ _ => norm_nonneg _)) (mul_le_mul_of_nonneg_left hu hs)
      (prod_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
      (Raise.cost_product hV d hq ha (hv.1.trans hS)) (Draw.positive_size hc) hb' he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Raw

/-! The total variation cost of all labels factors into the original activity and ordinary-child costs. -/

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

theorem raw_cost :
    Activity.size (raw g η h ht hd hr hp hY hB d U) ≤
      (whole g h hY hB).cost η.val *
        (Activity.size (active g η h d) * Activity.size (idle g η hr hp U B)) := by
  refine (sum_le_sum (s := univ) fun (x : Record A h B) _ => (carry_bound g η h hY hB _).trans
    (mul_le_mul_of_nonneg_left (attach_bound g η ht hd (active g η h d x.1)
      (idle g η hr hp U B x.2)) ((whole g h hY hB).cost_pos _).le)).trans_eq ?_
  rw [← mul_sum,Fintype.sum_prod_type]
  simp only [Activity.size,sum_mul,mul_sum]
  exact sum_comm

theorem raw_expense :
    Activity.size (raw g η h ht hd hr hp hY hB d U) ≤
      (Real.exp η.val * shrinkCost F η (width m:ℝ)⁻¹ ^ (Register.support D ∪ B).card) *
      ((Real.exp η.val * ∏ i, Activity.size (d (Cluster.site h i))) *
        (Real.exp η.val * (shrinkCost F η r * Activity.size U)^B.card)) := by
  rw [← whole_cost g η h hY hB]
  refine (raw_cost g η h ht hd hr hp hY hB d U).trans ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (active_cost g η h d) (idle_cost g η hr hp U)
      (sum_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg (Real.exp_pos _).le (prod_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)))
    ((whole g h hY hB).cost_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Attach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Channel

/-! Keep the actual active label arrays and the unmodified children as two independent finite records. -/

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

abbrev Touched (A : Type) (h : Packet H D) :=
  ∀ i, ↥(Cluster.site h i) → A

def active (x : Touched A h) : Space F (v) r (Register.support D) :=
  (occupied g h).product η g.protect (g.room.trans_lt g.small)
    (fun i => d (Cluster.site h i) (x i))

def idle (B : Finset Site) (x : Fin B.card → A) : Space F (r*u) r B :=
  (ordinary g hr hp B).product η g.protect g.small
    (fun i => Support.toSingle r (U (x i)))

theorem active_total :
    ∑ x, active g η h d x = (occupied g h).product η g.protect (g.room.trans_lt g.small)
      (fun i => ∑ a, d (Cluster.site h i) a) :=
  ((occupied g h).product η g.protect (g.room.trans_lt g.small)).map_sum
    (fun i => d (Cluster.site h i)) |>.symm

theorem idle_total :
    ∑ x, idle g η hr hp U B x = (ordinary g hr hp B).product η g.protect g.small
      (fun _ => Support.toSingle r (∑ a, U a)) := by
  rw [map_sum]
  exact ((ordinary g hr hp B).product η g.protect g.small).map_sum
    (fun _ => fun a => Support.toSingle r (U a)) |>.symm

theorem active_cost :
    Activity.size (active g η h d) ≤
      Real.exp η.val * ∏ i, Activity.size (d (Cluster.site h i)) := by
  refine (Lift.placed_cost ((occupied g h).product η g.protect (g.room.trans_lt g.small))
    (fun i => d (Cluster.site h i))).trans ?_
  exact mul_le_mul_of_nonneg_right
    (((occupied g h).norm_product_le η g.protect (g.room.trans_lt g.small)).trans_eq
      (occupied_cost g η h)) (prod_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)

theorem idle_cost :
    Activity.size (idle g η hr hp U B) ≤
      Real.exp η.val * (shrinkCost F η r * Activity.size U)^B.card := by
  refine (Lift.placed_cost ((ordinary g hr hp B).product η g.protect g.small)
    (fun _ => fun a => Support.toSingle r (U a))).trans ?_
  rw [prod_const,card_univ,Fintype.card_fin,mul_pow,← mul_assoc]
  have hs : Activity.size (fun a => Support.toSingle r (U a)) ≤ Activity.size U :=
    sum_le_sum fun _ _ => N.reindex_bound _ _ _
  exact mul_le_mul (((ordinary g hr hp B).norm_product_le η g.protect g.small).trans_eq
    (ordinary_cost g η hr hp B)) (pow_le_pow_left₀
      (sum_nonneg fun _ _ => norm_nonneg _) hs _) (pow_nonneg
        (sum_nonneg fun _ _ => norm_nonneg _) _)
      ((ordinary_cost g η hr hp B) ▸ (ordinary g hr hp B).cost_pos η.val).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end

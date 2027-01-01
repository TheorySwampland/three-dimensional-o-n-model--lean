module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Expense

/-! Price every genuine choice inside a packet with the same a priori bound on ordinary letters. -/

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
variable {M : Finset Site} {t : ℝ}
    (hD : Register.Cluster m H D) (hv : Lift.Vacant m M V D)

def fee (F : Frame κ) (η : Wide) (r K : ℝ) (m : ℕ) :=
  growth (Real.exp η.val) (shrinkCost F η (width m:ℝ)⁻¹)
    (shrinkCost F η r * K) (box m).card

theorem fee_one (F : Frame κ) (η : Wide) (r K : ℝ) (m : ℕ) :
    1 ≤ fee F η r K m := growth_one (Real.one_le_exp_iff.mpr η.nonneg) _ _ _

theorem larger (hv : Lift.Vacant m M V D) : output m V ⊆ output m D :=
  fun _ hx => by
    obtain ⟨X,hX,hx⟩ := Register.mem_output.mp hx
    exact Register.mem_output.mpr ⟨X,hv.1 hX,hx⟩

theorem budget (hB : Covered m (output m D) B) (hd : Disjoint (Register.support V) B)
    (hS : D ⊆ S) (hq : 0 < q) (ha : Fast.On q S d t) (hu : Activity.size U ≤ K) :
    Activity.size (raw g η (hD.1.mono hv.1) ht hd hr hp (larger hv) hB d U) ≤
      Cluster.price q (fee F η r K m) (size D) D.card * t^V.card := by
  let hV := hD.1.mono hv.1
  have hw : 0 ≤ shrinkCost F η (width m:ℝ)⁻¹ :=
    (Real.rpow_pos_of_pos (inv_pos.mpr (width_real m)) _).le
  have hs : 0 ≤ shrinkCost F η r := (Real.rpow_pos_of_pos g.geometry.step _).le
  have he : (Register.support V ∪ B).card ≤ size D + B.card := by
    refine (card_union_le ..).trans (Nat.add_le_add ?_ le_rfl)
    rw [← hD.1.support_card]
    exact card_le_card (fun x hx => by
      obtain ⟨X,hX,hx⟩ := Register.mem_support.mp hx
      exact Register.mem_support.mpr ⟨X,hv.1 hX,hx⟩)
  rw [Cluster.price,mul_assoc]
  exact (raw_expense g η hV ht hd hr hp (larger hv) hB d U).trans
    (absorb (Real.one_le_exp_iff.mpr η.nonneg) hw (mul_nonneg hs
      (sum_nonneg fun _ _ => norm_nonneg _)) (mul_le_mul_of_nonneg_left hu hs)
      (prod_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
      (cost_removed d hq ha (hv.1.trans hS) hv hV) (Cluster.positive_size hD)
      (child_count g hD.1 hB) he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end

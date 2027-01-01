module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast.Profile

/-! Multiply the input activity prices without losing a factor of the support weight. -/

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

variable {A : Type} [Fintype A] {B : Finset Site}
    (ht : 1/2+δ+u ≤ 1) (hd : Disjoint (Register.support D) B)
    (hr : r ≤ 1) (hp : ∃ p : ℤ, r = F.period^p)
    (hY : output m D ⊆ Y) (hB : Covered m Y B)
    (d : ∀ X : Finset Site, Activity A (Space F (r*(1/2+δ)) r X) X)
    (U : A → Mass F u)
variable {t : ℝ}

theorem cost_product (hq : 0 < q)
    (ha : Fast.On q S d t) (hd : D ⊆ S) :
    (∏ i, Activity.size (d (Cluster.site h i))) ≤
      ((q^2)^(size D-D.card))⁻¹ * t^D.card := by
  have he (i) : Activity.size (d (Cluster.site h i)) ≤
      (Bundle.weight (q^2) (Cluster.site h i))⁻¹ * t :=
    (le_inv_mul_iff₀ (Bundle.weight_pos (sq_pos_of_pos hq) _)).mpr
      (ha _ (hd (h.enumerate i).property))
  exact (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
    (fun i _ => he i)).trans_eq (by
      rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,Cluster.input_price h])

theorem cost_removed {M : Finset Site} (hq : 0 < q) (ha : Fast.On q S d t)
    (hD : V ⊆ S) (hv : Lift.Vacant m M V D) (hV : Packet H V) :
    (∏ i, Activity.size (d (Cluster.site hV i))) ≤
      ((q^2)^(size D-D.card))⁻¹ * t^V.card := by
  rw [← excess hv]
  exact cost_product hV d hq ha hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end

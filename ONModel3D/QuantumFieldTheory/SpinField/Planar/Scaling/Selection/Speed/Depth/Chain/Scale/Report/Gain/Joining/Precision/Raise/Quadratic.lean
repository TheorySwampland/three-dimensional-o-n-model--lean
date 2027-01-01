module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Cross

/-! The change on an occupied singleton is quadratic at the same scale as the vacant correction. -/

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
open Recovery.Letter (Word)
open Register (support)
open Calibration.Parent (address Entries)
open Letter.Period.Magnetic.Packing (Grid)
open UniqueCFT.Report (Law)
open Slot (Mass)
open Lift (Vacant)
variable (J : Finset (Grid m))
variable {A : Type} [Fintype A] (a₀ : A) (P L : Site → Word A m → Law A)
    (ht : 1/2+δ+u ≤ 1) (hr : r ≤ 1) (hp : ∃ p : ℤ, r = F.period^p)
    (d : Entries A F (r*(1/2+δ)) r) (U : A → Mass F u)
    {M : Finset Site} (hD : Register.Cluster m H D) (hv : Vacant m M V D)
variable {t C : ℝ} (hS : D ⊆ S) (hq : 0 < q)
    (ha : Fast.On q S d t) (hu : Activity.size U ≤ K) (ht₀ : 0 ≤ t) (hC : 0 ≤ C)
    (hL : ∀ i ∈ M, ∀ w, ∑ a, |(P i w).mass a - (L i w).mass a| ≤ C*t)

include hS hq ha hu ht₀ hC hL in
theorem cross_cost (hs : size D = 1) (hm : output m D ⊆ M) {B : ℝ}
    (hb : C * fee F η r K m ≤ B) :
    Activity.size (cross g η J a₀ P L ht hr hp d U hD) ≤
      Cluster.price q B (size D) D.card * t^2 := by
  obtain ⟨hd,hy⟩ := one_counts g hD hs
  have hv : Vacant m M D D := by simp [Vacant,Register.output]
  have he : (univ : Finset ↥(output m D)).card = 1 := by
    rw [card_univ,Fintype.card_coe,hy]
  unfold cross
  refine le_trans (alphabet_cost (K := C*t) univ (laws J a₀ P (output m D) hD.1)
    (laws J a₀ L (output m D) hD.1)
    (raw g η hD.1 ht (child_free J _ _) hr hp (Finset.Subset.refl _)
      (child_cover J _ _) d U) ?_) ?_
  · intro x i _
    exact hL i.val (hm i.property) _
  refine (mul_le_mul_of_nonneg_left
    (budget g η ht hr hp d U hD hv (child_cover J _ _) (child_free J _ _)
      hS hq ha hu) (pow_nonneg (mul_nonneg hC ht₀) _)).trans ?_
  rw [he,pow_one,Cluster.price,Cluster.price,hs,hd,Nat.sub_self,pow_zero,inv_one,
    mul_one,mul_one,pow_one,pow_one,pow_one]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hb (sq_nonneg t))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end

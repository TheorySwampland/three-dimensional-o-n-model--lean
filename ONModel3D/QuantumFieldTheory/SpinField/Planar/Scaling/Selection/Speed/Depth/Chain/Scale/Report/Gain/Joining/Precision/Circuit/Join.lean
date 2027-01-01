module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Scatter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Part
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Union

/-! Restore the true selected unmarked term without changing any compatible exterior test. -/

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
open Recovery.Letter (Word)
open Register (support)
open Calibration.Parent (address Entries)
open Letter.Period.Magnetic.Packing (Grid)
open UniqueCFT.Report (Law)
open Slot (Mass)
open Turn
open Draw (Mark output)
open Raise (Record child_free child_cover laws applyRows fee fee_one)
variable (J : Finset (Grid m))
variable {A : Type} [Fintype A] (a₀ : A) (P L : Site → Word A m → Law A)
    (ht : 1/2+δ+u ≤ 1) (hr : r ≤ 1) (hp : ∃ p : ℤ, r = F.period^p)
    (d : Entries A F (r*(1/2+δ)) r) (U : A → Mass F u)
    {M : Finset Site} {w : Mark D} (hc : Draw.Cluster m H w) (hv : Vacancy m M w V)
variable {t C : ℝ} (hS : D ⊆ S) (hq : 0 < q)
    (ha : Fast.On q S d t) (hu : Activity.size U ≤ K) (ht₀ : 0 ≤ t) (hC : 0 ≤ C)
    (hL : ∀ i ∈ M, ∀ w, ∑ a, |(P i w).mass a - (L i w).mass a| ≤ C*t)
variable {T : ℝ} {x : Bundle.Pair F u r} (hx : Raise.Tracks g d x S q T)

def joined (M : Finset Site) (q : ℝ) (x : Bundle.Pair F u r)
    (p : Law (↥(output m w) → A)) :=
  Lift.restoreSum p (scatter g η J a₀ P L ht hr hp d U hc M)
    (part g η q x hc rfl)

theorem joined_total (M : Finset Site) (q : ℝ) (x : Bundle.Pair F u r)
    (p : Law (↥(output m w) → A)) :
    ∑ y, joined g η J a₀ P L ht hr hp d U hc M q x p y = part g η q x hc rfl :=
  Lift.restoreSum_total _ _ _

theorem joined_test (M : Finset Site) (q : ℝ) (x : Bundle.Pair F u r)
    (p : Law (↥(output m w) → A)) (O : Space F (r*(1/2+δ)) r (output m w) →ₗ[ℝ] ℝ)
    (he : O (part g η q x hc rfl) =
      O (∑ y, raw g η hc.1 ht (child_free J (output m w) D) hr hp
        (places g hc.1 (Finset.Subset.refl _) w) (child_cover J _ _) d U y))
    (y : ↥(output m w) → A) :
    O (joined g η J a₀ P L ht hr hp d U hc M q x p y) =
      O (scatter g η J a₀ P L ht hr hp d U hc M y) := by
  rw [joined,Lift.restoreSum,Activity.residue,total,map_add,map_sub,map_smul,map_smul,
    he,sub_add_cancel]

include hS hq ha hu ht₀ hC hL hx in
theorem joined_cost (p : Law (↥(output m w) → A)) :
    Activity.size (joined g η J a₀ P L ht hr hp d U hc M q x p) ≤
      Cluster.price q (6 * max (max 1 C * fee F η r K m)
        (Cluster.overhead F η a m * T)) (size D) D.card * t^D.card := by
  have hc' : 0 ≤ max 1 C * fee F η r K m :=
    mul_nonneg (zero_le_one.trans (le_max_left _ _)) (zero_le_one.trans (fee_one ..))
  have hb : 0 ≤ Cluster.overhead F η a m * T :=
    mul_nonneg (zero_le_one.trans (Cluster.overhead_one ..)) (zero_le_one.trans hx.one)
  refine le_trans ?_ (Raise.packet_fee (Draw.positive_size hc) (Cluster.size_lower hc.1) hc' hb ht₀)
  refine (Lift.restoreSum_cost _ _ _).trans (add_le_add ?_ (part_small g η hx hc hS hq ha))
  exact mul_le_mul_of_nonneg_left
    (scatter_cost g η J a₀ P L ht hr hp d U hc hS hq ha hu ht₀ hC hL) zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end

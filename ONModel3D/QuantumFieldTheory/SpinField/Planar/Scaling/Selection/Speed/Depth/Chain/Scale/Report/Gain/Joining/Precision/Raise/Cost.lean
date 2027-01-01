module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Joined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Union
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Small

/-! Keep the input exponent and the exact number of activity and correction factors. -/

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
variable {T : ℝ} {x : Bundle.Pair F u r} (hx : Tracks g d x S q T)

include hS hq ha hu ht₀ hC hL hx in
theorem joined_cost (p : Law (↥(output m D) → A)) :
    Activity.size (joined g η J a₀ P L ht hr hp d U hD M q x p) ≤
      Cluster.price q (6 * max (max 1 C * fee F η r K m)
        (Cluster.overhead F η a m * T)) (size D) D.card * t^D.card := by
  have hc : 0 ≤ max 1 C * fee F η r K m :=
    mul_nonneg (zero_le_one.trans (le_max_left _ _)) (zero_le_one.trans (fee_one ..))
  have hb : 0 ≤ Cluster.overhead F η a m * T :=
    mul_nonneg (zero_le_one.trans (Cluster.overhead_one ..)) (zero_le_one.trans hx.one)
  refine le_trans ?_ (packet_fee (Cluster.positive_size hD) (Cluster.size_lower hD.1) hc hb ht₀)
  unfold joined
  refine le_trans (Lift.packet_cost _ _ _ ?_ ?_) (add_le_add le_rfl ?_)
  · unfold Cluster.price
    positivity
  · intro V hv
    rw [terms_at g η J a₀ P L ht hr hp d U hD hv]
    exact row_cost g η J a₀ P L ht hr hp d U hD hv hS hq ha hu ht₀ hC hL
  exact hx.part_small η hD hS hq ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end

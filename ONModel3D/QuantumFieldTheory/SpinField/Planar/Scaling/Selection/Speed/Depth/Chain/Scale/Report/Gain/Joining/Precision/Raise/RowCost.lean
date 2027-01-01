module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Rows

/-! Pay for each actual corrected packet, counting every missing singleton in the original degree. -/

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
theorem row_cost :
    Activity.size (row g η J a₀ P L ht hr hp d U hD hv) ≤
      Cluster.price q (max 1 C * fee F η r K m) (size D) D.card * t^D.card := by
  unfold row
  refine le_trans (alphabet_cost (K := C*t) (missing m D V)
    (laws J a₀ P (output m D) (hD.1.mono hv.1))
    (laws J a₀ L (output m D) (hD.1.mono hv.1))
    (raw g η (hD.1.mono hv.1) ht (child_free J _ _) hr hp (larger hv)
      (child_cover J _ _) d U) ?_) ?_
  · intro x i hi
    exact hL i.val (mem_sdiff.mp (hv.inside (mem_filter.mp hi).2)).1 _
  refine (mul_le_mul_of_nonneg_left
    (budget g η ht hr hp d U hD hv (child_cover J _ _) (child_free J _ _)
      hS hq ha hu) (pow_nonneg (mul_nonneg hC ht₀) _)).trans ?_
  exact charge hD.1 hv (zero_le_one.trans (fee_one ..)) hC ht₀

def terms (M : Finset Site) (V : Finset (Finset Site)) (_ : Finset Site) :=
  if h : Vacant m M V D then row g η J a₀ P L ht hr hp d U hD h else 0

theorem terms_at :
    terms g η J a₀ P L ht hr hp d U hD M V (output m (D \ V)) =
      row g η J a₀ P L ht hr hp d U hD hv := by
  rw [terms,dite_eq_left hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end

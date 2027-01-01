module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Rows

/-! Apply the real finite rules on a chosen marked packet and cancel every nonempty correction. -/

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

def row :=
  applyRows (missing m w V)
    (laws J a₀ P (output m w) (hc.1.mono hv.1))
    (laws J a₀ L (output m w) (hc.1.mono hv.1))
    (raw g η (hc.1.mono hv.1) ht (child_free J _ _) hr hp (places g hc.1 hv.1 w)
      (child_cover J _ _) d U)

theorem row_zero (hne : V ≠ D) :
    ∑ c, row g η J a₀ P L ht hr hp d U hc hv c = 0 :=
  Raise.alphabet_zero (missing m w V)
    (laws J a₀ P (output m w) (hc.1.mono hv.1))
    (laws J a₀ L (output m w) (hc.1.mono hv.1))
    (raw g η (hc.1.mono hv.1) ht (child_free J _ _) hr hp (places g hc.1 hv.1 w)
      (child_cover J _ _) d U) (hv.nonempty hne)

theorem row_total (h : Vacancy m M w D) :
    ∑ c, row g η J a₀ P L ht hr hp d U hc h c =
      ∑ x, raw g η hc.1 ht (child_free J (output m w) D) hr hp (places g hc.1 h.1 w)
        (child_cover J _ _) d U x := by
  have he : missing m w D = ∅ := by
    rw [← card_eq_zero,h.card,card_sdiff_of_subset (Finset.Subset.refl D),Nat.sub_self]
  rw [row,he]
  exact Raise.alphabet_total
    (laws J a₀ P (output m w) hc.1)
    (laws J a₀ L (output m w) hc.1)
    (raw g η hc.1 ht (child_free J _ _) hr hp (places g hc.1 h.1 w)
      (child_cover J _ _) d U)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Children
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Charge

/-! Evaluate the actual corrected rule on all occupied parents and its signed difference on the optional ones. -/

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

def laws (Y : Finset Site) (h : Packet H V)
    (x : Record A h (children J Y V)) (i : ↥Y) :=
  P i.val (word h a₀ x i.val)

def row :=
  applyRows (missing m D V)
    (laws J a₀ P (output m D) (hD.1.mono hv.1))
    (laws J a₀ L (output m D) (hD.1.mono hv.1))
    (raw g η (hD.1.mono hv.1) ht (child_free J _ _) hr hp (larger hv)
      (child_cover J _ _) d U)

theorem row_zero (hne : V ≠ D) :
    ∑ c, row g η J a₀ P L ht hr hp d U hD hv c = 0 :=
  alphabet_zero (missing m D V)
    (laws J a₀ P (output m D) (hD.1.mono hv.1))
    (laws J a₀ L (output m D) (hD.1.mono hv.1))
    (raw g η (hD.1.mono hv.1) ht (child_free J _ _) hr hp (larger hv)
      (child_cover J _ _) d U) (missing_nonempty hv hne)

theorem row_total (h : Vacant m M D D) :
    ∑ c, row g η J a₀ P L ht hr hp d U hD h c =
      ∑ x, raw g η hD.1 ht (child_free J (output m D) D) hr hp (Finset.Subset.refl _)
        (child_cover J _ _) d U x := by
  rw [row,missing_self]
  exact alphabet_total (laws J a₀ P (output m D) hD.1)
    (laws J a₀ L (output m D) hD.1)
    (raw g η hD.1 ht (child_free J _ _) hr hp (Finset.Subset.refl _)
      (child_cover J _ _) d U)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end

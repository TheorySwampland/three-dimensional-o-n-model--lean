module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Value

/-! Use the actual sum over vacant subfamilies for each marked output before extracting its singleton term. -/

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
    (M : Finset Site) {w : Mark D} (hc : Draw.Cluster m H w) (hv : Vacancy m M w V)
open Draw (Marked choices mem_choices)

def scattered (Y : Finset Site) (e : Marked) :
    Activity A (Space F (r*(1/2+δ)) r Y) Y :=
  if h : Draw.Cluster m H e.2 ∧ output m e.2 = Y then
    cast (congrArg (fun Z => Activity A (Space F (r*(1/2+δ)) r Z) Z) h.2)
      (scatter g η J a₀ P L ht hr hp d U h.1 M)
  else 0

include hc in
theorem scattered_at :
    scattered g η J a₀ P L ht hr hp d U M (output m w) ⟨D,w⟩ =
      scatter g η J a₀ P L ht hr hp d U hc M := by
  rw [scattered,dite_eq_left (And.intro hc rfl)]
  rfl

variable (x : Bundle.Pair F u r) (p : ∀ Y : Finset Site, Law (↥Y → A))

theorem scattered_test (q : ℝ) (hs : size D ≠ 1)
    (O : Space F (r*(1/2+δ)) r (output m w) →ₗ[ℝ] ℝ)
    (he : O (part g η q x hc rfl) =
      O (∑ c, raw g η hc.1 ht (child_free J (output m w) D) hr hp
        (places g hc.1 (Finset.Subset.refl _) w) (child_cover J _ _) d U c))
    (c : ↥(output m w) → A) :
    O (value g η J a₀ P L ht hr hp d U M x p q (output m w) ⟨D,w⟩ c) =
      O (scattered g η J a₀ P L ht hr hp d U M (output m w) ⟨D,w⟩ c) := by
  rw [scattered_at g η J a₀ P L ht hr hp d U M hc,value,
    dite_eq_left (And.intro hc rfl),dite_eq_right hs]
  exact joined_test g η J a₀ P L ht hr hp d U hc M q x _ O he c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end

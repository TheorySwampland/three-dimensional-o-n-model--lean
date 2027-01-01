module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.RowCost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Packet

/-! Restore exactly the unlabelled parent after summing over all choices of vacant corrections. -/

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

def joined (M : Finset Site) (q : ℝ) (x : Bundle.Pair F u r)
    (p : Law (↥(output m D) → A)) :=
  Lift.restoreSum p
    (Lift.scatter m M (terms g η J a₀ P L ht hr hp d U hD M) D)
    (part g η q x hD rfl)

theorem joined_total (M : Finset Site) (q : ℝ) (x : Bundle.Pair F u r)
    (p : Law (↥(output m D) → A)) :
    ∑ y, joined g η J a₀ P L ht hr hp d U hD M q x p y = part g η q x hD rfl :=
  Lift.restoreSum_total _ _ _

theorem joined_test (M : Finset Site) (q : ℝ) (x : Bundle.Pair F u r)
    (p : Law (↥(output m D) → A)) (O : Space F (r*(1/2+δ)) r (output m D) →ₗ[ℝ] ℝ)
    (he : O (part g η q x hD rfl) =
      O (∑ y, raw g η hD.1 ht (child_free J (output m D) D) hr hp
        (Finset.Subset.refl _) (child_cover J _ _) d U y)) (y : ↥(output m D) → A) :
    O (joined g η J a₀ P L ht hr hp d U hD M q x p y) =
      O (Lift.scatter m M (terms g η J a₀ P L ht hr hp d U hD M) D y) := by
  have hh : Vacant m M D D := by simp [Vacant,Register.output]
  refine Lift.packet_test _ _ _ _ ?_ ?_ y
  · intro V hv W hW he'
    rw [he',terms_at g η J a₀ P L ht hr hp d U hD hv]
    refine row_zero g η J a₀ P L ht hr hp d U hD hv (fun e => ?_)
    subst V
    simp [Register.output] at he'
    exact hW.ne_empty he'
  simp only [terms,dite_eq_left hh]
  rw [row_total]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end

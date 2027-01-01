module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Charge

/-! Sum precisely over legal vacancy choices and retain the original total test. -/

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
def pieces (M : Finset Site) (V : Finset (Finset Site)) :=
  if h : Vacancy m M w V then row g η J a₀ P L ht hr hp d U hc h else 0

def scatter (M : Finset Site) :=
  ∑ V ∈ D.powerset, pieces g η J a₀ P L ht hr hp d U hc M V

theorem total (M : Finset Site) :
    ∑ a, scatter g η J a₀ P L ht hr hp d U hc M a =
      ∑ x, raw g η hc.1 ht (child_free J (output m w) D) hr hp
        (places g hc.1 (Finset.Subset.refl _) w) (child_cover J _ _) d U x := by
  simp only [scatter,Finset.sum_apply]
  rw [sum_comm,sum_eq_single D]
  · rw [pieces,dite_eq_left (kept m M w)]
    exact row_total g η J a₀ P L ht hr hp d U hc (kept m M w)
  · intro V _ hne
    rw [pieces]
    split
    · rename_i hv
      exact row_zero g η J a₀ P L ht hr hp d U hc hv hne
    simp only [Pi.zero_apply,sum_const_zero]
  · exact fun h => (h (mem_powerset.mpr (Finset.Subset.refl _))).elim

include hS hq ha hu ht₀ hC hL in
theorem scatter_cost :
    Activity.size (scatter g η J a₀ P L ht hr hp d U hc M) ≤
      2^D.card * (Cluster.price q (max 1 C * fee F η r K m) (size D) D.card * t^D.card) := by
  let Z := Cluster.price q (max 1 C * fee F η r K m) (size D) D.card * t^D.card
  have hz : 0 ≤ Z := by
    have hh := zero_le_one.trans (fee_one F η r K m)
    unfold Z Cluster.price
    positivity
  refine (Lift.size_sum _ _).trans
    ((sum_le_sum (g := fun _ => Z) (fun V _ => ?_)).trans_eq ?_)
  · rw [pieces]
    split
    · rename_i hv
      exact row_cost g η J a₀ P L ht hr hp d U hc hv hS hq ha hu ht₀ hC hL
    simpa only [Activity.size,Pi.zero_apply,norm_zero,sum_const_zero] using hz
  · rw [sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end

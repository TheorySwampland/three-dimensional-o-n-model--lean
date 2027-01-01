module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Row

/-! Account exactly for the number of corrections at vacant parents after selecting the representatives. -/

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

include hv ht₀ hC in
theorem charge (h : Packet H D) (hk : 0 ≤ K) :
    (C*t)^(missing m w V).card * (Cluster.price q K (size D) D.card * t^V.card) ≤
      Cluster.price q (max 1 C * K) (size D) D.card * t^D.card := by
  have hd := Cluster.size_lower h
  have hk' := card_sdiff_add_card_eq_card hv.1
  have hl : C^(D \ V).card ≤ (max 1 C)^size D :=
    (pow_le_pow_left₀ hC (le_max_right ..) _).trans
      (pow_le_pow_right₀ (le_max_left ..) (by omega))
  rw [hv.card,Cluster.price,Cluster.price,mul_pow,mul_pow]
  calc
    _ = C^(D \ V).card *
        (K^size D * ((q^2)^(size D-D.card))⁻¹ * (t^(D \ V).card * t^V.card)) := by ring
    _ ≤ _ := by
      rw [← pow_add,hk']
      exact (mul_le_mul_of_nonneg_right hl (by positivity :
        0 ≤ K^size D * ((q^2)^(size D-D.card))⁻¹ * t^D.card)).trans_eq (by ring)

include hS hq ha hu ht₀ hC hL in
theorem row_cost :
    Activity.size (row g η J a₀ P L ht hr hp d U hc hv) ≤
      Cluster.price q (max 1 C * fee F η r K m) (size D) D.card * t^D.card := by
  unfold row
  refine le_trans (Raise.alphabet_cost (K := C*t) (missing m w V)
    (laws J a₀ P (output m w) (hc.1.mono hv.1))
    (laws J a₀ L (output m w) (hc.1.mono hv.1))
    (raw g η (hc.1.mono hv.1) ht (child_free J _ _) hr hp (places g hc.1 hv.1 w)
      (child_cover J _ _) d U) ?_) ?_
  · intro x i hi
    exact hL i.val ((Lift.marked_only hv.2.1).1 (mem_filter.mp hi).2) _
  refine (mul_le_mul_of_nonneg_left
    (budget g η ht (child_free J _ _) hr hp d U hc hv (child_cover J _ _) hS hq ha hu)
    (pow_nonneg (mul_nonneg hC ht₀) _)).trans ?_
  exact charge hv ht₀ hC hc.1 (zero_le_one.trans (fee_one ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end

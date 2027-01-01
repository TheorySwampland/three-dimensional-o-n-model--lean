module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Quadratic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Lone

/-! Identify the sole quadratic remainder in degree one with the fixed-registration calculation. -/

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
variable {t C : ℝ} (hS : D ⊆ S) (hq : 0 < q)
    (ha : Fast.On q S d t) (hu : Activity.size U ≤ K) (ht₀ : 0 ≤ t) (hC : 0 ≤ C)
    (hL : ∀ i ∈ M, ∀ w, ∑ a, |(P i w).mass a - (L i w).mass a| ≤ C*t)
variable (x : Bundle.Pair F u r) (p : ∀ Y : Finset Site, Law (↥Y → A)) {T : ℝ}
open Draw (Marked choices mem_choices)
open Raise (Tracks)

include hc in
theorem original (hs : size D = 1) (ho : output m w = Y) :
    Register.output m D = Y :=
  (Draw.lone hc.1 hs w).symm.trans ho

include hc in
theorem original_cluster (hs : size D = 1) : Register.Cluster m H D :=
  ⟨hc.1,by rw [← Draw.lone hc.1 hs w]; exact hc.2⟩

def original_change (hs : size D = 1) (ho : output m w = Y) :
    Activity A (Space F (r*(1/2+δ)) r Y) Y :=
  cast (congrArg (fun Z => Activity A (Space F (r*(1/2+δ)) r Z) Z)
    (original hc hs ho))
    (Raise.cross g η J a₀ P L ht hr hp d U (original_cluster hc hs))

theorem original_zero (hs : size D = 1) (ho : output m w = Y) :
    ∑ c, original_change g η J a₀ P L ht hr hp d U hc hs ho c = 0 := by
  have he := original hc hs ho
  cases he
  exact Raise.cross_zero g η J a₀ P L ht hr hp d U (original_cluster hc hs)

include hS hq ha hu ht₀ hC hL in
theorem original_cost (hs : size D = 1) (ho : output m w = Y)
    (hm : Y ⊆ M) {B : ℝ} (hb : C * fee F η r K m ≤ B) :
    Activity.size (original_change g η J a₀ P L ht hr hp d U hc hs ho) ≤
      Cluster.price q B (size D) D.card * t^2 := by
  have he := original hc hs ho
  cases he
  exact Raise.cross_cost g η J a₀ P L ht hr hp d U (original_cluster hc hs)
    hS hq ha hu ht₀ hC hL hs hm hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end

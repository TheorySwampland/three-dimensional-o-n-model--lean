module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Scattered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Next

/-! Test the restored higher terms against the uncoloured parent product on their actual registered supports. -/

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
variable (x : Bundle.Pair F u r) (p : ∀ Y : Finset Site, Law (↥Y → A))
    (b : Entries A F (r*(1/2+δ)) r)

local notation "v₀" => r*(1/2+δ)

def uncolored (he : output m w = Y) : Space F (v₀) r Y :=
  cast (congrArg (Space F (v₀) r) he)
    (∑ c, raw g η hc.1 ht (child_free J (output m w) D) hr hp
      (places g hc.1 (Finset.Subset.refl _) w) (child_cover J _ _) d U c)

theorem color_test (q : ℝ) (he : output m w = Y) (hs : size D ≠ 1)
    (O : Space F (v₀) r Y →L[ℝ] ℝ)
    (ho : O (part g η q x hc he) = O (uncolored g η J ht hr hp d U hc he))
    (c : ↥Y → A) :
    O (value g η J a₀ P L ht hr hp d U M x p q Y ⟨D,w⟩ c) =
      O (scattered g η J a₀ P L ht hr hp d U M Y ⟨D,w⟩ c) := by
  subst Y
  exact scattered_test g η J a₀ P L ht hr hp d U M hc x p q hs O.toLinearMap ho c

include g in
theorem first_empty (S : Finset (Finset Site)) (hy : Y.card ≠ 1) :
    (choices m H S Y).filter (fun e => size e.1 = 1) = ∅ := by
  refine eq_empty_of_forall_notMem fun e he => ?_
  obtain ⟨hh,hs⟩ := mem_filter.mp he
  obtain ⟨_,hc,ho⟩ := mem_choices.mp hh
  apply hy
  rw [← original hc hs ho]
  exact (Raise.one_counts g (original_cluster hc hs) hs).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end

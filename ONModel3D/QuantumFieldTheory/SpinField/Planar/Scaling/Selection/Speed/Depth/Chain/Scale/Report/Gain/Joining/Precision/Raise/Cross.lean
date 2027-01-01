module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Growth

/-! Separate the occupied single child acted on by the change in the parent rule. -/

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

def cross :=
  applyRows univ (laws J a₀ P (output m D) hD.1)
    (laws J a₀ L (output m D) hD.1)
    (raw g η hD.1 ht (child_free J _ _) hr hp (Finset.Subset.refl _)
      (child_cover J _ _) d U)

theorem cross_zero : ∑ c, cross g η J a₀ P L ht hr hp d U hD c = 0 := by
  obtain ⟨i,hi⟩ := hD.2.1
  exact alphabet_zero univ (laws J a₀ P (output m D) hD.1)
    (laws J a₀ L (output m D) hD.1)
    (raw g η hD.1 ht (child_free J _ _) hr hp (Finset.Subset.refl _)
      (child_cover J _ _) d U) ⟨⟨i,hi⟩,mem_univ _⟩

include g hD in
theorem one_counts (hs : size D = 1) :
    D.card = 1 ∧ (output m D).card = 1 := by
  have hu := hD.1.output_card g.nonneg g.large
  have hv := Cluster.size_lower hD.1
  have hw := card_pos.mpr hD.2.1
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end

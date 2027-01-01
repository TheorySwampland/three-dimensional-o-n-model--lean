module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Catalogue

/-! All parent corrections of a selected packet are in its output. Enlarging the ambient test does not change them. -/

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

variable {M' : Finset Site}

theorem Vacancy.relocate {M : Finset Site} (hv : Vacancy m M w V) (he : output m w ⊆ M') :
    Vacancy m M' w V := by
  refine ⟨hv.1,?_,hv.2.2⟩
  have he' := image_mono (Lift.marker m) (hv.inside.trans he)
  rwa [(Lift.marked_only hv.2.1).2] at he'

theorem pieces_local (hm : output m w ⊆ M) (hm' : output m w ⊆ M') :
    pieces g η J a₀ P L ht hr hp d U hc M V =
      pieces g η J a₀ P L ht hr hp d U hc M' V := by
  rw [pieces,pieces]
  by_cases h : Vacancy m M w V
  · rw [dite_eq_left h,dite_eq_left (h.relocate hm')]
    rfl
  rw [dite_eq_right h,dite_eq_right (fun h' => h (h'.relocate hm))]

theorem scatter_local (hm : output m w ⊆ M) (hm' : output m w ⊆ M') :
    scatter g η J a₀ P L ht hr hp d U hc M =
      scatter g η J a₀ P L ht hr hp d U hc M' :=
  sum_congr rfl fun _ _ => pieces_local g η J a₀ P L ht hr hp d U M hc hm hm'

theorem value_local (hm : Y ⊆ M) (hm' : Y ⊆ M') (q : ℝ) (e : Marked) :
    value g η J a₀ P L ht hr hp d U M x p q Y e =
      value g η J a₀ P L ht hr hp d U M' x p q Y e := by
  unfold value
  split
  · rename_i he
    unfold joined
    rw [scatter_local g η J a₀ P L ht hr hp d U M he.1
      (he.2.subset.trans hm) (he.2.subset.trans hm')]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end

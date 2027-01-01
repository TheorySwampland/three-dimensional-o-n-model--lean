module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.First

/-! Combine the singleton response with the remainders and recover the exact selected unmarked term. -/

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

theorem single_add (q : ℝ) (he : output m w = Y) :
    single g η x q Y D + ∑ c, value g η J a₀ P L ht hr hp d U M x p q Y ⟨D,w⟩ c =
      part g η q x hc he := by
  rw [value_total g η J a₀ P L ht hr hp d U M hc x p q he,single]
  by_cases hs : size D = 1
  · rw [dite_eq_left (And.intro (original_cluster hc hs) (And.intro (original hc hs he) hs)),
      ite_eq_left hs,add_zero]
    exact (part_eq g η q x hc (original_cluster hc hs) he (original hc hs he)).symm
  rw [dite_eq_right (fun h => hs h.2.2),ite_eq_right hs,zero_add]

theorem selected (q : ℝ) (e : ↥(choices m H S Y)) :
    Bundle.extend F r g.room Y
      (Draw.price e.val.1 • single g η x q Y e.val.1 +
        ∑ c, (Draw.price e.val.1 • value g η J a₀ P L ht hr hp d U M x p q Y e.val) c) =
      Draw.selected g η q x e := by
  have he := (mem_choices.mp e.property).2
  simp only [Pi.smul_apply,← smul_sum,← smul_add]
  rw [single_add g η J a₀ P L ht hr hp d U M he.1 x p q he.2,map_smul]
  suffices ∀ Z (h : output m e.val.2 = Z),
      Bundle.extend F r g.room Z (part g η q x he.1 h) =
        cast (congrArg (Space F u r) h) (Draw.merge g η he.1.1 e.val.2 q (fun _ => x)) from
    congrArg (Draw.price e.val.1 • ·) (this Y he.2)
  rintro Z rfl
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end

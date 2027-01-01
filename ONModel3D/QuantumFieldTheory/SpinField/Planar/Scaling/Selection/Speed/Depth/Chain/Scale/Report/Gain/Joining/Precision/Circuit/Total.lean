module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Sum

/-! The full measured next activity extends to exactly the marked layer of the unmarked trajectory. -/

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

variable (b : Entries A F (r*(1/2+δ)) r)

theorem next_sum (q : ℝ)
    (hb : ∑ c, b Y c = ∑ e ∈ choices m H S Y, Draw.price e.1 • single g η x q Y e.1) :
    Bundle.extend F r g.room Y
      (∑ c, next g η J a₀ P L ht hr hp d U M x p b q S Y c) =
      ∑ i : ↥(choices m H S Y), Draw.selected g η q x i := by
  simp only [next,Pi.add_apply,Finset.sum_apply,sum_add_distrib,hb]
  rw [sum_comm (s := univ) (t := choices m H S Y),← sum_add_distrib,map_sum,← sum_attach]
  exact sum_congr rfl fun i _ => selected g η J a₀ P L ht hr hp d U M x p q i

open Cluster (child_mem child_output)
theorem extension (q : ℝ) (hc : Draw.Covers m H Y S)
    (hz : Y.card ≠ 1 → b Y = 0)
    (hb : ∀ y, Y = {y} → ∑ c, b {y} c =
      ∑ i : Grid m, Raise.part g η q x (Register.mem_fiber.mp (child_mem g y i)).1
        (child_output y i)) :
    Bundle.extend F r g.room Y
      (∑ c, next g η J a₀ P L ht hr hp d U M x p b q S Y c) =
      ∑ i : ↥(choices m H S Y), Draw.selected g η q x i := by
  refine next_sum g η J a₀ P L ht hr hp d U M x p b q ?_
  by_cases he : Y.card = 1
  · obtain ⟨y,rfl⟩ := card_eq_one.mp he
    exact (hb y rfl).trans (single_sum g η x q hc).symm
  rw [hz he,single_absent g η x q S he]
  simp only [Pi.zero_apply,sum_const_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end

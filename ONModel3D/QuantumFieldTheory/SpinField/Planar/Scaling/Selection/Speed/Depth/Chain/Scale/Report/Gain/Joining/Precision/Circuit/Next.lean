module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transfer

/-! Transfer the prescribed linear part and the complete real packet remainder between finite layers. -/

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

include hq ha hu ht₀ hC hL in
theorem value_cost (hm : Y ⊆ M) (hx : Tracks g d x S q T) {e : Marked}
    (he : e ∈ choices m H S Y) :
    Activity.size (value g η J a₀ P L ht hr hp d U M x p q Y e) ≤
      Cluster.price q (bound F η r K C T a m) (size e.1) e.1.card * t^(Fast.order e.1) := by
  obtain ⟨hd,hc,rfl⟩ := mem_choices.mp he
  rw [value,dite_eq_left (And.intro hc rfl),Fast.order]
  by_cases hs : size e.1 = 1
  · rw [dite_eq_left hs,ite_eq_left hs]
    exact original_cost g η J a₀ P L ht hr hp d U M hc hd hq ha hu ht₀ hC hL hs rfl hm
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans (fee_one ..))).trans
        (covered_fee ..))
  rw [dite_eq_right hs,ite_eq_right hs]
  exact joined_cost g η J a₀ P L ht hr hp d U hc hd hq ha hu ht₀ hC hL hx _

variable (b : Entries A F (r*(1/2+δ)) r)

def next (q : ℝ) (S : Finset (Finset Site)) : Entries A F (r*(1/2+δ)) r :=
  fun Y => b Y + ∑ e ∈ choices m H S Y, Draw.price e.1 • value g η J a₀ P L ht hr hp d U M x p q Y e

include hq hu hC in
theorem transfer {R W L₀ Z : ℝ} {S' : Finset (Finset Site)}
    (hm : ∀ Y ∈ S', Y ⊆ M) (hx : Tracks g d x S q T)
    (hb : ∀ Y ∈ S', Y.card ≠ 1 → b Y = 0)
    (h₁ : ∀ t, 0 ≤ t → t ≤ W → Fast.On q S d t → ∀ Y ∈ S', Y.card = 1 →
      Activity.size (b Y) ≤ R/4*t + L₀*Z)
    (h₂ : ∀ t, 0 ≤ t → t ≤ W → Fast.On q S d t → ∀ i ∈ M, ∀ w,
      ∑ a, |(P i w).mass a - (L i w).mass a| ≤ C*t) :
    Transfer m H (bound F η r K C T a m) R L₀ q W Z S S' d
      (next g η J a₀ P L ht hr hp d U M x p b q S) := by
  constructor
  intro t ht₀ hW ha Y hY
  exact ⟨b Y,value g η J a₀ P L ht hr hp d U M x p q Y,rfl,hb Y hY,h₁ t ht₀ hW ha Y hY,
    fun _ he => value_cost g η J a₀ P L ht hr hp d U M hq ha hu ht₀ hC
      (h₂ t ht₀ hW ha) x p (hm Y hY) hx he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end

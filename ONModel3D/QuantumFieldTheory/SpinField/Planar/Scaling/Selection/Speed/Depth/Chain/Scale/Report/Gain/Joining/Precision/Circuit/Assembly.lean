module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Uncolored

/-! All finite unmarked outputs tested against the same exterior use the exact sum of their vacant subfamilies. -/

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

def assembled (S : Finset (Finset Site)) : Entries A F (v₀) r :=
  fun Y c => ∑ e ∈ choices m H S Y, Draw.price e.1 • scattered g η J a₀ P L ht hr hp d U M Y e c

local notation "v" => value g η J a₀ P L ht hr hp d U M x p q Y
local notation "s" => scattered g η J a₀ P L ht hr hp d U M Y
local notation "G" => Finset.filter (fun e : Marked => Register.size (Sigma.fst e) = 1) (choices m H S Y)

theorem assembly_test (O : Space F (v₀) r Y →L[ℝ] ℝ) (c : ↥Y → A)
    (hz : Y.card ≠ 1 → b Y = 0)
    (hs : Y.card = 1 →
      O (b Y c + ∑ e ∈ G, Draw.price e.1 • v e c) =
      O (∑ e ∈ G, Draw.price e.1 • s e c))
    (ho : ∀ {D : Finset (Finset Site)} {w : Mark D}, D ⊆ S → ∀ (hc : Draw.Cluster m H w)
      (he : output m w = Y), size D ≠ 1 →
        O (part g η q x hc he) = O (uncolored g η J ht hr hp d U hc he)) :
    O (next g η J a₀ P L ht hr hp d U M x p b q S Y c) =
      O (assembled g η J a₀ P L ht hr hp d U M S Y c) := by
  have hh : O (b Y c + ∑ e ∈ G, Draw.price e.1 • v e c) =
      O (∑ e ∈ G, Draw.price e.1 • s e c) := by
    by_cases h : Y.card = 1
    · exact hs h
    rw [first_empty g S h,hz h,sum_empty,sum_empty,Pi.zero_apply,add_zero]
  simp only [next,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,assembled]
  rw [← sum_filter_add_sum_filter_not _ (fun e => size e.1 = 1),
    ← sum_filter_add_sum_filter_not (choices m H S Y) (fun e => size e.1 = 1),
    ← add_assoc,map_add,hh,map_add]
  refine congrArg (_ + ·) ?_
  rw [map_sum,map_sum]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨h₁,h₂⟩ := mem_filter.mp he
  obtain ⟨hd,hc,hy⟩ := mem_choices.mp h₁
  rw [map_smul,map_smul,color_test g η J a₀ P L ht hr hp d U M hc x p q hy h₂ O
    (ho hd hc hy h₂) c]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end

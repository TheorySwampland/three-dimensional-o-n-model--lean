module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Region

/-! The terminal payment only uses the number of top sites and the last-layer estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open Vacuum (pieces distant)
open Translation.Packet (Reading labels packets mem_packets total value)
open Stress.Fixed.Construction.Mesh.Root
open Shield.Frontier.Letter (Mesh Register)
open Precision.Count (Connected)
open scoped Classical Topology
open Real (exp)
open Filter Metric

variable {m j n N ℓ k p : ℕ} {H r u δ s B c v : ℝ} {t : ℂ}
    {U U' : ℕ → Finset Site} {M X W : Finset Site}
    {D S P V : Finset (Finset Site)} {z b : Reading}
    {q q' : ℂ → Reading} {w : ℕ → Finset Site → ℂ}
    {R : Register Site}

open Turn
open Turn.Draw (Marked)
variable {T : Finset (Finset Site)} {v₀ : Marked}


variable {L D₀ a κ : ℝ}
    {A : Type} [MeasurableSpace A]

structure Prepared (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (N : ℕ) (Z : Tilt A)
    (t : ℂ) (g : Finset Site → ℂ) (L D₀ κ c : ℝ) : Prop where
  nonneg : 0 ≤ H
  plain : Packet.Plain m H U N Z
  empty : g ∅ = 1
  price : Packet.Tariff m H U (N+1) (Packet.fixed (feeAt L D₀)) t (tariff m H L κ*‖t‖)
  first : 0 < κ
  terminal : End m H U N (read g) t (lastCost L D₀ N t) c

theorem prepare (geo : Geometry m H r u δ) (h : Cheap H L D₀ a s)
    (hk : 0 < κ) (hc : c ≤ Real.log 2) (K : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (Z : Tilt A) (U : ℕ → Finset Site), Packet.Plain m H U N Z →
      (U (N+1)).card ≤ K →
      ∀ t ∈ ball (0:ℂ) s, ∀ g : Finset Site → ℂ, g ∅ = 1 →
      Unpriced m H U g t L D₀ N → Prepared m H U N Z t g L D₀ κ c := by
  filter_upwards [final_small H L s K c hc] with N hs Z U hp hu t ht g he hg
  have ht' : ‖t‖ ≤ s := (show ‖t‖ < s by simpa using ht).le
  exact ⟨geo.positive.le,hp,he,h.tariff geo.positive.le ht,hk,
    hg.end_of_small h geo.positive.le ht' (Nat.cast_le.mpr hu) hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end

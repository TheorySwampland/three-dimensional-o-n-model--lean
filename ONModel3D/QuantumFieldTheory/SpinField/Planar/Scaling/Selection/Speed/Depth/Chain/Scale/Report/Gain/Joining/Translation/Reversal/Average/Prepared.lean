module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Unpriced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Region

/-! The physical preparation retains the averaged intermediate table as the common numerator and denominator witness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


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

open Translation.Packet (allowance capacity weight)
open Precision.Count (constant fee fee_pos degree neighbors)
variable {L D₀ a K C κ ρ : ℝ}

variable {g : Finset Site → ℂ}

open Translation.Packet (grid seedRegister remaining)
open Attach (starts)
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    {Z : Tilt A} {f : Finset Site → ℂ} {y : ℝ}

structure Prepared (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (N : ℕ) (Z : Tilt A)
    (t : ℂ) (g : Finset Site → ℂ) (L D₀ κ c : ℝ) : Prop where
  nonneg : 0 ≤ H
  plain : Packet.Plain m H U N Z
  empty : g ∅ = 1
  legal : Legal m H U N (read g) t
  price : Packet.Tariff m H U (N+1) (Packet.fixed (feeAt L D₀)) t (tariff m H L κ*‖t‖)
  first : 0 < κ
  terminal : End m H U N (read g) t (lastCost L D₀ N t) c

theorem prepare (geo : Geometry m H r u δ) (h : Cheap H L D₀ a s)
    (hk : 0 < κ) (hc : c ≤ Real.log 2) :
    ∀ᶠ N : ℕ in atTop, ∀ Z : Tilt A,
      (region m Z.zone (N+1)).card ≤ (box (m+1)).card →
      ∀ t ∈ ball (0:ℂ) s, ∀ g : Finset Site → ℂ, g ∅ = 1 →
      (∀ j ≤ N, Unpriced m H (region m Z.zone) g t L D₀ j) →
      Prepared m H (region m Z.zone) N Z t g L D₀ κ c := by
  filter_upwards [final_small H L s (box (m+1)).card c hc] with N hs Z hu t ht g he hg
  have ht' : ‖t‖ ≤ s := (show ‖t‖ < s by simpa using ht).le
  exact ⟨geo.positive.le,region_plain ..,he,Unpriced.legal (fun j hj => hg j hj.le)
    h geo.positive.le ht',h.tariff geo.positive.le ht,hk,(hg N le_rfl).end_of_small
    h geo.positive.le ht' (Nat.cast_le.mpr hu) hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average
end

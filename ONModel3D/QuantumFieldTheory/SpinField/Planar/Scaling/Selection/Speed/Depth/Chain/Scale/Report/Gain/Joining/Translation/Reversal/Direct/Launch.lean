module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Bill

/-! Select a prefix by its own observation length while the final measurement stays at the actual stop. -/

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

open Translation.Packet (capacity grid seedRegister firstRegister remaining)
open Attach (starts)
variable {κ y : ℝ} {A : Type} [MeasurableSpace A]
    {Z : Tilt A} {g f : Finset Site → ℂ}

def launchValue (m : ℕ) (H : ℝ) (hH : 0 ≤ H) (U : ℕ → Finset Site) (ℓ : ℕ)
    (Z : Tilt A) (M : Finset Site) (f : Finset Site → ℂ) (W : Finset Site) (t : ℂ) :=
  short m H U t 0 (Packet.root m M W) (remaining Z hH (seedRegister m M) W)
    (inserted f W) (ℓ/4)

def kept (m : ℕ) (H : ℝ) (hH : 0 ≤ H) (U : ℕ → Finset Site) (ℓ : ℕ)
    (Z : Tilt A) (M : Finset Site) (f : Finset Site → ℂ) (t : ℂ) :=
  ∑ W ∈ starts (grid Z.zone hH) (seedRegister m M) Z.zone,
    t^W.card * launchValue m H hH U ℓ Z M f W t

theorem retained_eq (hH : 0 ≤ H) (hκ : 0 < κ) :
    Attach.retained (grid Z.zone hH) Z.zone (fun i => {i}) ((seedRegister m M).current 0)
      (fun _ => (κ:ℂ)*t) (fun W => refundAt κ W * launchValue m H hH U ℓ Z M f W t) ℓ 0 =
      kept m H hH U ℓ Z M f t := by
  rw [kept,Attach.retained]
  refine sum_congr rfl fun W hW => ?_
  have he := mem_powerset.mp (mem_filter.mp hW).1
  rw [saved,Attach.keep,ite_eq_left (Nat.zero_le _),ite_eq_left he]
  exact first_refund hκ W _ _

theorem Bill.first_layer (h : Bill m H U N Z M t g f w κ v B y)
    (geo : Geometry m H r u δ) (hc : 0 ≤ c) (hb : 0 ≤ B) (hℓ : ℓ ≤ N)
    (hy : exp (c*ℓ) ≤ y)
    (hw : W ∈ starts (grid Z.zone h.nonneg) (seedRegister m M) Z.zone) :
    Attach.Layers ℓ (N+1) (capacity H) B c v 1
      (firstRegister (seedRegister m M) m W)
      (refundAt κ W * Packet.value H (pieces (lattice H) Z.zone)
        (remaining Z h.nonneg (seedRegister m M) W)
        (Packet.restore t (read g)) (Packet.restore t (inserted f W)))
      (refundAt κ W * launchValue m H h.nonneg U ℓ Z M f W t) := by
  obtain ⟨cost,c',ht,he,hef⟩ := h.terminal
  have hz : read g ∅ = 1 := by simpa [read,support] using h.empty
  have hm : (firstRegister (seedRegister m M) m W).current 1 = Packet.root m M W := by
    rw [Packet.first_eq (by rfl) (by rfl),Packet.seed_current]
  have hd : remaining Z h.nonneg (seedRegister m M) W ⊆ labels H U 1 := by
    rw [labels,h.plain.start]
    exact Packet.remaining_subset _
  have hh := Final.program (j := 0) (R := firstRegister (seedRegister m M) m W)
    (α := refundAt κ W) (b := inserted f W) geo he
    (fun i hi => h.plain.parents _ (Nat.succ_pos i) (by omega))
    hc ((Nat.div_le_self ..).trans hℓ) (hy.trans ht) hz hb h.positive h.price
    (fun _ => rfl) (fun _ => rfl) (Nat.zero_le _) hd (by simpa only [hm,Nat.sub_zero] using hef W hw)
  simp only [actual,scaled_value,labels,h.plain.start,rise,hm,Nat.sub_zero] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end

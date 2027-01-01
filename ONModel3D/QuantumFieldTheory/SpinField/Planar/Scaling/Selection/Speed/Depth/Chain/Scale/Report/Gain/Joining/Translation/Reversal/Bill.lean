module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Execute

/-! The numerator can omit the prices at occupied microscopic sites. Its total and the unmarked pressure use the same closed gas. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal


open Reference Finset
open Acceleration.Register
open Vacuum (pieces distant)
open Translation.Packet (Reading labels packets mem_packets total value capacity
  grid seedRegister firstRegister remaining)
open Stress.Fixed.Construction.Mesh.Root
open Shield.Frontier.Letter (Mesh Register)
open Precision.Count (Connected)
open Attach (starts sumRate)
open scoped Classical Topology
open Real (exp log)
open Filter Metric

variable {m j n N k : ℕ} {H r u δ s B c v κ C y : ℝ} {t : ℂ}
    {U : ℕ → Finset Site} {M W : Finset Site}
    {w : ℕ → Finset Site → ℂ}
    {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    {Z : Tilt A} {g f : Finset Site → ℂ}

structure Bill (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (N : ℕ) (Z : Tilt A)
    (M : Finset Site) (t : ℂ) (g f : Finset Site → ℂ) (w : ℕ → Finset Site → ℂ)
    (κ v B y : ℝ) : Prop where
  nonneg : 0 ≤ H
  plain : Packet.Plain m H U N Z
  empty : g ∅ = 1
  legal : Legal m H U N (read g) t
  price : Packet.Tariff m H U (N+1) (Packet.fixed w) t v
  first : 0 < κ
  cost : exp 2 * κ * ‖t‖ ≤ v
  terminal : ∃ d c, y ≤ exp (c*N) ∧ End m H U N (read g) t d c ∧
    ∀ W ∈ starts (grid Z.zone nonneg) (seedRegister m M) Z.zone,
      Final m H U t (read g) w d B 0 (Packet.root m M W)
        (remaining Z nonneg (seedRegister m M) W) (inserted f W) (refundAt κ W) N

variable (h : Bill m H U N Z M t g f w κ v B y)

include h

omit [Fintype A] [Nonempty A] in
theorem Bill.positive : 0 ≤ v :=
  (mul_nonneg (mul_pos (Real.exp_pos _) h.first).le (norm_nonneg _)).trans h.cost

omit [Fintype A] [Nonempty A] in
theorem Bill.tail (geo : Geometry m H r u δ) (hy : 1 ≤ y) (hb : 0 ≤ B)
    (hw : W ∈ starts (grid Z.zone h.nonneg) (seedRegister m M) Z.zone) :
    Attach.Layers 1 (N+1) (capacity H) B (log y) v 1
      (firstRegister (seedRegister m M) m W)
      (refundAt κ W * Packet.value H (pieces (lattice H) Z.zone)
        (remaining Z h.nonneg (seedRegister m M) W)
        (Packet.restore t (read g)) (Packet.restore t (inserted f W)))
      (refundAt κ W * f W) := by
  obtain ⟨cost,c,hy₁,he,hef⟩ := h.terminal
  have hz : read g ∅ = 1 := by simpa [read,Acceleration.Register.support] using h.empty
  have hm : (firstRegister (seedRegister m M) m W).current 1 = Packet.root m M W := by
    rw [Packet.first_eq (by rfl) (by rfl),Packet.seed_current]
  have hd : remaining Z h.nonneg (seedRegister m M) W ⊆ labels H U 1 := by
    rw [labels,h.plain.start]
    exact Packet.remaining_subset _
  have hh := Final.weighted (j := 0) (R := firstRegister (seedRegister m M) m W)
    (α := refundAt κ W) (b := inserted f W) geo he
    (fun i hi => h.plain.parents _ (Nat.succ_pos i) (by omega)) h.legal
    hy hy₁ hz hb h.positive h.price
    (fun _ => rfl) (fun _ => rfl) (Nat.zero_le _) hd (by simpa only [hm,Nat.sub_zero] using hef W hw)
  simpa [actual,scaled_value,labels,h.plain.start,rise,hm,short,inserted,Acceleration.Register.support] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end

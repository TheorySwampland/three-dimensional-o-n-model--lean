module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Program
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Start
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The first activation may carry a separate scalar tariff. Its refund cancels both in the actual marked sum and in the retained series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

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

open Translation.Packet (grid seedRegister firstRegister remaining)
open Attach (starts)
open Reflect.Readout (Reads)
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {Z : Tilt A} {F : Test A} {g f : Finset Site → ℂ}

open Translation.Packet (capacity)
variable {κ C : ℝ} {G L : ℂ → Finset Site → ℂ}

variable {cost : Finset Site → ℝ}
    {h : Program m H U N Z M F G L w s κ C B c}

theorem first_refund (hκ : 0 < κ) (V : Finset Site) (z t : ℂ) :
    (∏ _i ∈ V, ((κ:ℂ)*t)) * (refundAt κ V * z) = t^V.card * z := by
  have hp : (κ:ℂ)^V.card ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hκ.ne')
  rw [prod_const,mul_pow,refundAt]
  calc
    _ = ((κ:ℂ)^V.card * ((κ:ℂ)^V.card)⁻¹) * (t^V.card*z) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hp,one_mul]

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem retained_eq (hH : 0 ≤ H) (hκ : 0 < κ) :
    Attach.retained (grid Z.zone hH) Z.zone (fun i => {i}) ((seedRegister m M).current 0)
      (fun _ => (κ:ℂ)*t) (fun W => refundAt κ W * launchValue m H hH U ℓ Z M G L W t) ℓ 0 =
      kept m H hH U ℓ Z M G L t := by
  rw [kept,Finset.sum_apply,Attach.retained]
  refine sum_congr rfl fun W hW => ?_
  have he := mem_powerset.mp (mem_filter.mp hW).1
  rw [saved,Attach.keep,ite_eq_left (Nat.zero_le _),ite_eq_left he,Pi.mul_apply]
  exact first_refund hκ W _ _

omit [MeasurableSingletonClass A] in
theorem Program.first_layer (h : Program m H U N Z M F G L w s κ C B c)
    (geo : Geometry m H r u δ) (hc : 0 ≤ c) (hb : 0 ≤ B) (hℓ : ℓ ≤ N)
    (ht : t ∈ ball (0:ℂ) s)
    (hw : W ∈ starts (grid Z.zone h.nonneg) (seedRegister m M) Z.zone) :
    Attach.Layers ℓ (N+1) (capacity H) B c (C*‖t‖) 1
      (firstRegister (seedRegister m M) m W)
      (refundAt κ W * Packet.value H (pieces (lattice H) Z.zone)
        (remaining Z h.nonneg (seedRegister m M) W)
        (Packet.restore t (read (G t))) (Packet.restore t (inserted (L t) W)))
      (refundAt κ W * launchValue m H h.nonneg U ℓ Z M G L W t) := by
  obtain ⟨cost,he,hef⟩ := h.terminal t ht
  have hv := (mul_pos (Real.exp_pos _) h.first).le.trans h.cost
  have h₀ := h.price.tariff h.nonneg ht
  have hz : read (G t) ∅ = 1 := by simpa [read,support] using (h.start t ht).empty
  have hm : (firstRegister (seedRegister m M) m W).current 1 = Packet.root m M W := by
    rw [Packet.first_eq (by rfl) (by rfl),Packet.seed_current]
  have hd : remaining Z h.nonneg (seedRegister m M) W ⊆ labels H U 1 := by
    rw [labels,h.plain.start]
    exact Packet.remaining_subset _
  have hh := Final.layers (j := 0) (R := firstRegister (seedRegister m M) m W)
    (α := refundAt κ W) (b := inserted (L t) W) geo he
    (fun i hi => h.plain.parents _ (Nat.succ_pos i) (by omega)) (h.legal _ ht)
    hc hℓ hz hb (mul_nonneg hv (norm_nonneg _)) h₀
    (fun _ => rfl) (fun _ => rfl) (Nat.zero_le _) hd (by simpa only [hm,Nat.sub_zero] using hef W hw)
  simp only [actual,scaled_value,labels,h.plain.start,rise,hm,Nat.sub_zero] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end

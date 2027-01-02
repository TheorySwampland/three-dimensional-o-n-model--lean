module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Packet.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Packet sweeps for a coarse grid cut. The grid centers
stay away from both sweep centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.First

open Set Metric
open Refined.Piece (Edge edge amount Price)
open Refined.Clearance (Family Fine)
open Cap.Twist.Packet (east north supports Grid Shape)
open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open scoped ENNReal

variable {s w r A C : ℝ} {p c z : ℂ} {N S T O : Set ℂ}
    {K L : Finset (ℂ × ℝ)} {i j : ℂ × ℝ} {m n : ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H} {B : VonNeumannAlgebra H}

theorem remote (hc : ‖c‖ = 10) (hz : ‖z‖ ≤ 6) : 1 ≤ dist c z := by
  rw [dist_eq_norm]
  exact (show 1 ≤ ‖c‖ - ‖z‖ by linarith only [hc,hz]).trans (norm_sub_norm_le ..)

theorem boxes (h : Family K s 20 m) (ho : ∀ i ∈ K, ‖i.1‖ ≤ 6)
    (ge : Grid p east w s) (gn : Grid p north w s) {i j : ℕ}
    (hi : i < Packet.count w s) (hj : j < Packet.count w s) :
    Family (supports (supports K p east w s i) p north w s j) s 20 (m+4) := by
  have h₁ := ge.family h (fun i hi => .inr (remote Packet.east_norm (ho i hi))) hi
  refine gn.family h₁ (fun i hi => Or.inr ?_) hj
  rcases Finset.mem_insert.mp hi with rfl|hi
  · exact Packet.separation
  rcases Finset.mem_insert.mp hi with rfl|hi
  · exact Packet.separation
  exact remote Packet.north_norm (ho _ hi)

theorem price [TopologicalSpace.SeparableSpace H]
    (h : Shape K s N S T) (hm : Seamless M)
    (f : Fine s (Clearance.width (m+4)) 20) (g : Family K s 20 m)
    (ho : ∀ i ∈ K, ‖i.1‖ ≤ 6) (hp : ‖p‖ ≤ 2)
    (ha : ∀ z ∈ S, M (ball z (100*s)) ≤ B)
    (hh : ∀ z ∈ S, dist z p ≤ w) (hb : ∀ z ∈ S, ‖z‖ ≤ 2)
    (hw : s ≤ w) (hl : w ≤ 1)
    (hc : Price M Ω (m+4) C) (hC : 0 ≤ C) :
    Blend.Growth B Ω (M N) (M T) (M S) ((Packet.count w s:ℝ)^2 * amount C s) 30 := by
  intro d hd Y hy hn hx
  have ge : Grid p east w s := ⟨hp,Packet.east_norm,f.small,f.pos,hw,hl⟩
  have gn : Grid p north w s := ⟨hp,Packet.north_norm,f.small,f.pos,hw,hl⟩
  have hv : 0 ≤ amount C s * d^30 := by unfold amount; positivity
  rw [sq,mul_assoc,mul_assoc]
  refine Packet.sweep h ge hm hx hh (mul_nonneg (Nat.cast_nonneg _) hv) ?_
  intro i hi
  refine Packet.sweep (h.prior f.pos p east w i) gn hm hx (fun z hz => hh z hz.1) hv ?_
  intro j hj
  exact Packet.single ((h.prior f.pos p east w i).prior f.pos p north w j) hm f
    (boxes g ho ge gn hi hj) hc (fun z hz => ha z hz.1.1) hd hy hn hx
    (fun _ hz _ hy => Packet.diameter ge gn hb hz hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.First
end

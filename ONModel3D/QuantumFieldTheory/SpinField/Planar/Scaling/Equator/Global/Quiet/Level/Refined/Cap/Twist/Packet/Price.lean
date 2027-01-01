module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Packet.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Piece.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Polynomial control of all bounded preparations on the original
charge. Only the short packet itself must have an enlarged disk
inside the preparation algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Packet

open Set Metric
open Refined.Piece (charge Edge edge)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {s w t a r R : ℝ} {p c z y : ℂ} {N S T : Set ℂ}
    {K L : Finset (ℂ × ℝ)} {i j : ℂ × ℝ} {m n : ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}

open Refined.Clearance (Family Fine)
open Refined.Piece (Price amount)
open Read.Dyadic (Detects)

variable [TopologicalSpace.SeparableSpace H] {V : VonNeumannAlgebra H}
    {Y : H →L[ℂ] H} {C d : ℝ}

omit [TopologicalSpace.SeparableSpace H] in
theorem single (h : Shape K s N S T) (hm : Seamless M) (f : Fine s (Clearance.width m) 20)
    (g : Family K s 20 m) (hc : Price M Ω m C)
    (ha : ∀ z ∈ S, M (ball z (100*s)) ≤ V)
    (hd : 1 ≤ d) (hy : Y ∈ V.commutant) (hn : ‖Y‖ ≤ Real.exp d) (hx : ‖Y Ω‖ = 1)
    (hs : ∀ z ∈ S, ∀ y ∈ S, dist z y ≤ s/16) :
    charge M (Y Ω) N S T ≤ ENNReal.ofReal (amount C s * d^30) := by
  rcases S.eq_empty_or_nonempty with he|⟨z,hz⟩
  · rw [h.empty hm hx he]
    exact bot_le
  have ht : ∀ y ∈ S, dist y z ≤ 40*s := fun y hh => (hs y hh z hz).trans
    (by linarith only [f.pos])
  exact (h.row z ht).part hm f g (hc.test f.pos hd (anti (ha z hz) hy) hn hx) hx hs

theorem price (h : Shape K s N S T) (hm : Seamless M)
    (f : Fine s (Clearance.width (m+4)) 20) (g : Family K s 20 m)
    (ho : ∀ i ∈ K, i.2 ≤ 4) (hp : ‖p‖ ≤ 2)
    (ha : ∀ z ∈ S, M (ball z (100*s)) ≤ V)
    (hh : ∀ z ∈ S, dist z p ≤ w) (hb : ∀ z ∈ S, ‖z‖ ≤ 2)
    (hw : s ≤ w) (hl : w ≤ 1)
    (hc : Price M Ω (m+4) C) (hC : 0 ≤ C) :
    Blend.Growth V Ω (M N) (M T) (M S) ((count w s:ℝ)^2 * amount C s) 30 := by
  intro d hd Y hy hn hx
  have ge : Grid p east w s := ⟨hp,east_norm,f.small,f.pos,hw,hl⟩
  have gn : Grid p north w s := ⟨hp,north_norm,f.small,f.pos,hw,hl⟩
  have hv : 0 ≤ amount C s * d^30 := by unfold amount; positivity
  rw [sq,mul_assoc,mul_assoc]
  refine sweep h ge hm hx hh (mul_nonneg (Nat.cast_nonneg _) hv) ?_
  intro i hi
  refine sweep (h.prior f.pos p east w i) gn hm hx (fun z hz => hh z hz.1) hv ?_
  intro j hj
  exact single ((h.prior f.pos p east w i).prior f.pos p north w j) hm f
    (boxes g ho ge gn hi hj) hc (fun z hz => ha z hz.1.1) hd hy hn hx
    (fun _ hz _ hy => diameter ge gn hb hz hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Packet
end

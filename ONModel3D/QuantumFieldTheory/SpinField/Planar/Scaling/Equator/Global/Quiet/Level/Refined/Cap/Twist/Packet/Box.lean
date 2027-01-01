module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Packet.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every packet has diameter at most a sixteenth of the
preparation scale, yet its conditioning boundary needs at most
four circles beyond the original list. -/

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

def strip (p c : ℂ) (w s : ℝ) (i : ℕ) :=
  layer c (radius p c w s i) (radius p c w s (i+1))

def prior (N S : Set ℂ) (p c : ℂ) (w s : ℝ) (i : ℕ) :=
  base N S c (radius p c w s i)

theorem close (g : Grid p c w s) (hz : z ∈ strip p c w s n)
    (hy : y ∈ strip p c w s n) : |dist z c - dist y c| ≤ step s := by
  have hp : 0 < radius p c w s n := by linarith only [g.low n]
  have hl (z : ℂ) (h : z ∈ strip p c w s n) :
      dist z c ∈ Ioo (radius p c w s n) (radius p c w s n + step s) := by
    have hv := h.2
    rw [closure_ball c hp.ne'] at hv
    rw [← advance]
    exact ⟨lt_of_not_ge (fun hc => hv (mem_closedBall.mpr hc)),mem_ball.mp h.1⟩
  have hx := hl z hz
  have hw := hl y hy
  rw [abs_le]
  constructor <;> linarith only [hx.1,hx.2,hw.1,hw.2]

theorem diameter (g : Grid p east w s) (h : Grid p north w s)
    (hb : ∀ z ∈ S, ‖z‖ ≤ 2)
    (hz : z ∈ S ∩ strip p east w s n ∩ strip p north w s m)
    (hy : y ∈ S ∩ strip p east w s n ∩ strip p north w s m) :
    dist z y ≤ s/16 := by
  have hd := near (hb z hz.1.1) (hb y hy.1.1) (close g hz.1.2 hy.1.2) (close h hz.2 hy.2)
  unfold step at hd
  linarith only [hd,g.positive]

theorem Shape.prior (h : Shape K s N S T) (hs : 0 < s) (p c : ℂ) (w : ℝ) (i : ℕ) :
    Shape (supports K p c w s i) s (Packet.prior N S p c w s i) (S ∩ strip p c w s i) T := by
  have hk : K ⊆ supports K p c w s i :=
    (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  exact (h.mono hk).next hs (by simp [supports]) (by simp [supports])

theorem boxes (h : Clearance.Family K s 20 m) (ho : ∀ i ∈ K, i.2 ≤ 4)
    (ge : Grid p east w s) (gn : Grid p north w s) {i j : ℕ}
    (hi : i < count w s) (hj : j < count w s) :
    Clearance.Family (supports (supports K p east w s i) p north w s j) s 20 (m+4) := by
  refine gn.family (ge.family h (fun j hj => Or.inl (ho j hj)) hi) ?_ hj
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl|ha
  · exact .inr separation
  rcases Finset.mem_insert.mp ha with rfl|ha
  · exact .inr separation
  exact .inl (ho _ ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Packet
end

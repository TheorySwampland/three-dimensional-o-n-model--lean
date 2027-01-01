module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Packet.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Telescope the exact increments of a cumulative ball instead
of carrying the support of every past radial cut. -/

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

variable [TopologicalSpace.SeparableSpace H]

theorem advance (i : ℕ) :
    radius p c w s (i+1) = radius p c w s i + step s := by
  rw [radius,radius,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc]

theorem sweep (h : Shape K s N S T) (g : Grid p c w s) (hm : Seamless M)
    (hx : ‖x‖ = 1) (hh : ∀ z ∈ S, dist z p ≤ w) (ht : 0 ≤ t)
    (hc : ∀ i < count w s, charge M x (base N S c (radius p c w s i))
      (S ∩ layer c (radius p c w s i) (radius p c w s (i+1))) T ≤ ENNReal.ofReal t) :
    charge M x N S T ≤ ENNReal.ofReal ((count w s:ℝ)*t) := by
  let ρ := radius p c w s
  have he : S ∩ ball c (ρ (count w s)) = S :=
    inter_eq_left.mpr (fun z hz => mem_ball.mpr (g.finish (hh z hz)))
  suffices ∀ i ≤ count w s, charge M x N (S ∩ ball c (ρ i)) T ≤ ENNReal.ofReal ((i:ℝ)*t) by
    simpa only [he] using this _ le_rfl
  intro i
  induction i with
  | zero =>
    intro _
    have hv : S ∩ ball c (ρ 0) = ∅ := eq_empty_iff_forall_notMem.mpr
      fun z hz => (Grid.start (c := c) (s := s) (hh z hz.1)).not_gt (mem_ball.mp hz.2)
    have ha : Shape (insert (c,ρ 0) K) s N (S ∩ ball c (ρ 0)) T :=
      (h.mono (Finset.subset_insert _ _)).cut (Finset.mem_insert_self ..)
    rw [ha.empty hm hx hv]
    exact bot_le
  | succ i ih =>
    intro hi
    have hl : ρ i ≤ ρ (i+1) := by
      rw [show ρ (i+1) = ρ i + step s from advance i]
      exact le_add_of_nonneg_right g.spacing.le
    rw [h.extend hm hx g.positive (by linarith only [g.low i]) hl c]
    refine (add_le_add (ih (Nat.le_of_succ_le hi)) (hc i hi)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) ht,Nat.cast_succ,add_mul,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Packet
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Packet.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Packet.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Two extra circles per coordinate suffice on each observer.
Their radii stay clear of the original supports and the other
coordinate uses a different center. -/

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

open Refined.Clearance (Family)

theorem extend (h : Family K s R n) (hi : s^4 ≤ i.2) (hl : i.2 ≤ R)
    (hd : ∀ j ∈ K, j ≠ i → s^4 ≤ dist i j) :
    Family (insert i K) s R (n+1) := by
  refine ⟨(Finset.card_insert_le ..).trans (Nat.add_le_add_right h.count _),?_,?_,?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hi
    exact h.lower j hj
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hl
    exact h.upper j hj
  intro j hj k hk hn
  rcases Finset.mem_insert.mp hj with h₁|h₁
  · subst j
    exact hd _ ((Finset.mem_insert.mp hk).resolve_left hn.symm) hn.symm
  rcases Finset.mem_insert.mp hk with h₂|h₂
  · subst k
    rw [dist_comm]
    exact hd _ h₁ hn
  exact h.gap _ h₁ _ h₂ hn

def supports (K : Finset (ℂ × ℝ)) (p c : ℂ) (w s : ℝ) (i : ℕ) :=
  insert (c,radius p c w s (i+1)) (insert (c,radius p c w s i) K)

theorem Grid.family (g : Grid p c w s) (h : Family K s 20 m)
    (hd : ∀ j ∈ K, j.2 ≤ 4 ∨ 1 ≤ dist c j.1) (hi : n < count w s) :
    Family (supports K p c w s n) s 20 (m+2) := by
  have ht := fourth g.positive g.thin
  have hs : s^4 ≤ 1 := ht.trans (by unfold step; linarith only [g.thin])
  have he (i : ℕ) (j : ℂ × ℝ) (hj : j ∈ K) :
      s^4 ≤ dist (c,radius p c w s i) j := by
    rw [Prod.dist_eq,Real.dist_eq]
    rcases hd j hj with hl|hl
    · apply le_max_of_le_right
      exact (show s^4 ≤ radius p c w s i - j.2 by linarith only [g.low i,hl,hs]).trans
        (le_abs_self _)
    exact le_max_of_le_left (hs.trans hl)
  have hv : radius p c w s n ≤ radius p c w s (n+1) := by
    rw [advance]
    exact le_add_of_nonneg_right g.spacing.le
  have hr := extend (i := (c,radius p c w s n)) h
    (by dsimp; linarith only [g.low n,hs]) (by dsimp; linarith only [g.high hi,hv])
    (fun j hj _ => he n j hj)
  refine extend (i := (c,radius p c w s (n+1))) hr
    (by dsimp; linarith only [g.low (n+1),hs]) (by dsimp; linarith only [g.high hi]) ?_
  intro j hj _
  rcases Finset.mem_insert.mp hj with rfl|hj
  · rw [Prod.dist_eq,Real.dist_eq,advance,add_sub_cancel_left]
    exact le_max_of_le_right (ht.trans (le_abs_self _))
  exact he _ j hj

theorem separation : 1 ≤ dist north east := by
  have h := Complex.abs_im_le_norm (north-east)
  rw [dist_eq_norm]
  exact le_trans (by norm_num [north,east]) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Packet
end

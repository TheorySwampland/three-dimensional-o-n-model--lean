module

public import ONModel3D.StatisticalMechanics.Cylinder.Anchor.Moment
import Mathlib.Tactic

/-! The sum of the two squared colours equals the block volume minus
the sum of all remaining squared colours. The latter expression gives
a smooth extension of the tilt which is fixed along the first axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Anchor

open Function MeasureTheory FixedCenter.Large FixedCenter.Four.Pair Stiffness
open Mark (vectors)
open FixedCenter.Large.Sign (energy flip flip_other flip_hidden Blind)

variable {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {h : ℝ}
    {f g : (V → ℝ) → ℝ}

variable {N : ℕ+} {j : Fin N}

def other (j : Fin N) (f : (V → ℝ) → ℝ) (x : V → SpinSpace N) :=
  ∑ k ∈ (Finset.univ.erase (0:Fin N)).erase j, f (pick k x)

omit [DecidableEq V] in
theorem smooth_other (j : Fin N) (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (other j f) :=
  ContDiff.sum fun k _ => hf.comp (smooth_pick k)

omit [Fintype V] in
theorem fixed_other (j : Fin N) (f : (V → ℝ) → ℝ) : fixed 0 (other j f) := by
  intro x i u
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [pick_other (Finset.ne_of_mem_erase (Finset.mem_erase.mp hk).2)]

omit [Fintype V] [DecidableEq V] in
theorem swapped_other (j : Fin N) (f : (V → ℝ) → ℝ) : swapped 0 j (other j f) := by
  intro r σ
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp hk
  rw [pick_swap,Equiv.swap_apply_of_ne_of_ne (Finset.ne_of_mem_erase h₂) h₁]

omit [Fintype V] [DecidableEq V] in
theorem blind_other (j : Fin N) (f : (V → ℝ) → ℝ) : Blind j (fun σ => other j f (vectors σ)) := by
  intro ε σ
  refine Finset.sum_congr rfl fun k hk => congrArg f (funext fun i => ?_)
  exact flip_other ε σ i (Finset.ne_of_mem_erase hk)

omit [DecidableEq V] in
theorem smooth_energy (J : V → V → ℝ) : ContDiff ℝ 1 (energy J) := by
  unfold energy
  fun_prop

def spectator (J : V → V → ℝ) (j : Fin N) (s : Finset V) (t : ℝ) (x : V → SpinSpace N) :=
  Real.exp (other j (energy J) x + t * (other j (square s) x - s.card))

omit [DecidableEq V] in
theorem smooth_spectator (J : V → V → ℝ) (j : Fin N) (s : Finset V) (t : ℝ) :
    ContDiff ℝ 1 (spectator J j s t) :=
  ((smooth_other j (smooth_energy J)).add (contDiff_const.mul
    ((smooth_other j (smooth_square s)).sub contDiff_const))).exp

theorem fixed_spectator (J : V → V → ℝ) (j : Fin N) (s : Finset V) (t : ℝ) :
    fixed 0 (spectator J j s t) := fun x i u => by
  simp only [spectator, fixed_other j _ x i u]

omit [DecidableEq V] in
theorem swapped_spectator (J : V → V → ℝ) (j : Fin N) (s : Finset V) (t : ℝ) :
    swapped 0 j (spectator J j s t) := fun r σ => by
  simp only [spectator,swapped_other j _ r σ]

omit [Fintype V] [DecidableEq V] in
theorem other_square (hj : j ≠ 0) (s : Finset V) (σ : V → Spin N) :
    other j (square s) (vectors σ) - s.card = -(square s (read 0 σ) + square s (read j σ)) := by
  have hh : ∑ k, square s (read k σ) = (s.card:ℝ) := by
    have hu (i : V) : ∑ k, (σ i).val k ^ 2 = 1 := by
      have := norm_eq_of_mem_sphere (σ i)
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
      simpa only [Real.norm_eq_abs,sq_abs] using this
    simp only [square,read,pick,vectors]
    rw [Finset.sum_comm]
    simp [hu]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0:Fin N)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)] at hh
  change (∑ k ∈ (Finset.univ.erase (0:Fin N)).erase j, square s (read k σ)) - _ = _
  linarith

omit [DecidableEq V] in
theorem spectator_eq (J : V → V → ℝ) (hj : j ≠ 0) (s : Finset V) (t : ℝ) (σ : V → Spin N) :
    spectator J j s t (vectors σ) = Real.exp (other j (energy J) (vectors σ)) *
      Real.exp (-(t * (square s (read 0 σ) + square s (read j σ)))) := by
  rw [spectator,other_square hj,mul_neg,Real.exp_add]

theorem prior_compare (hs : ∀ i j, J i j = J j i) (hJ : ∀ i j, 0 ≤ J i j)
    (hN : 2 ≤ N.val) (hj : j ≠ 0) (s : Finset V) (h t : ℝ) :
    let G := fun σ => Sign.mass J (fun _ => h) (read 0 σ) *
      (Wick.partition J (read j σ) * Real.exp (other j (energy J) (vectors σ)))
    (∫ σ, Real.exp (-t * diagonal J h s (read 0 σ)) * G σ ∂LeeYang.prior V N) ≤
    ∫ σ, Real.exp (-t * (square s (read 0 σ) - square s (read j σ))) * G σ ∂LeeYang.prior V N := by
  have hu := comparison hs hJ hN hj (smooth_spectator J j s t)
    (fixed_spectator J j s t) (swapped_spectator J j s t) (fun _ => (Real.exp_pos _).le) s h t
  refine le_trans (le_of_eq ?_) (le_trans hu (le_of_eq ?_))
  · refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only
    rw [spectator_eq J hj,show -t * diagonal J h s (read 0 σ) =
      t * (square s (read 0 σ) + square s (read j σ) - diagonal J h s (read 0 σ)) +
        -(t * (square s (read 0 σ) + square s (read j σ))) by ring, Real.exp_add]
    ring
  · refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only
    rw [spectator_eq J hj,tilt,show -t * (square s (read 0 σ) - square s (read j σ)) =
      2*t*square s (read j σ) + -(t * (square s (read 0 σ) + square s (read j σ))) by ring,
      Real.exp_add]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Anchor
end

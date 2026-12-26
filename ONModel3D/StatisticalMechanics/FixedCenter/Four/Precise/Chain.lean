module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Terminal

/-! The entropy of a terminal record is the sum of the expected proposal costs
multiplied by the corresponding coin probabilities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise

open MeasureTheory LeeYang Moderate Scan Information PhaseDiagram

variable {N : ℕ+} {a b : Fin N} {T κ : Type} [Fintype T] [DecidableEq T] [Fintype κ]
  {R : ℕ} {H : Config T N → ℝ} (hab : a ≠ b) (hH : Continuous H)
  (P : Plan T R) (j : Fin R) (D : Channel (T → Spin N) κ)

theorem scaled_step (i : Slot T R) :
    scaled H P (step hab hH D P i) = P.p (stage i) * scaled H P (proposed hab hH D P i) := by
  rw [scaled, scaled, sum_step, mul_left_comm]

def proposals : Table T R N := fun x => proposed hab hH D P (P.atSite j x)

theorem scaled_stage :
    scaled H P (fun ω σ => ∑ x, step hab hH D P (P.atSite j x) ω σ) =
      P.p j * avg H P (proposals hab hH P j D) := by
  rw [scaled_sum P hH Finset.univ (fun x => step_tame hab hH D P (P.atSite j x)),
    ← scaled_sites P hH (f := proposals hab hH P j D)
      (fun x => proposed_tame hab hH D P (P.atSite j x)),
    scaled_sum P hH Finset.univ (f := proposals hab hH P j D)
      (fun x => proposed_tame hab hH D P (P.atSite j x))]
  simp only [scaled_step, stage_atSite, Finset.mul_sum, proposals]

theorem info_chain (h₀ : ∀ σ, D.entropy (record hab hH ∅ σ) = 0) :
    info hab hH P j D = ∑ r ∈ Finset.Iic j, P.p r * avg H P (proposals hab hH P r D) := by
  have he (ω : Tape T R) (σ : Config T N) :
      D.entropy (terminal hab hH P j ω σ) = ∑ r ∈ Finset.Iic j, ∑ x,
        step hab hH D P (P.atSite r x) ω σ := by
    have ht := telescope hab H P ω j σ (fun S => D.entropy (record hab hH S σ))
    rw [h₀ σ, sub_zero] at ht
    exact ht
  unfold info
  simp only [he]
  rw [scaled_sum P hH _ (fun r ω =>
    tame_sum Finset.univ fun x => step_tame hab hH D P (P.atSite r x) ω)]
  exact Finset.sum_congr rfl fun r _ => scaled_stage hab hH P r D

variable {k : ℕ} {β s h : ℝ}

theorem info_chain_prior (P : Plan (DyadicTorus k) R) (j : Fin R)
    (B : Channel (DyadicTorus k → Spin N) κ) :
    let H := dyadicAction β a b k s h
    let hH := Record.continuous_dyadicAction β a b k s h
    let D := B.rebase (priorLaw β a b k s h)
    info hab hH P j D = ∑ r ∈ Finset.Iic j, P.p r * avg H P (proposals hab hH P r D) := by
  intro H hH D
  refine info_chain hab hH P j D fun σ => ?_
  have hm (i : κ) : D.mass (record hab hH ∅ σ) i = D.ref i := by
    have hi := Variance.look_empty hab hH ((B.cont i).comp Record.continuous_lower) σ
    exact hi.trans (Record.integral_lattice (B.cont i)).symm
  simp only [Channel.entropy, hm, div_self (D.ref_pos _).ne', Real.log_one, mul_zero,
    Finset.sum_const_zero]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise
end

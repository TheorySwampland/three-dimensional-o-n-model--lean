module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Pendant
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan.Coin

/-! A visit has zero cost unless its coin succeeds. Averaging that coin is exact
because its proposed reading uses only the preceding history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise

open MeasureTheory LeeYang Moderate Information Scan PhaseDiagram
open Moderate.Variance (Tame)
open scoped Classical

variable {N : ℕ+} {a b : Fin N} {T κ : Type} [Fintype T] [DecidableEq T] [Fintype κ]
  {R : ℕ} {H : Config T N → ℝ} (hab : a ≠ b) (hH : Continuous H)
  (D : Channel (T → Spin N) κ) (P : Plan T R) (i : Slot T R)

def proposed (ω : Tape T R) (σ : Config T N) : ℝ :=
  if accept hab H P ω σ i then
    D.increment (posterior hab hH (pre hab H P ω i) σ)
      (record hab hH (insert (.inr (P.site i)) (pre hab H P ω i σ)) σ)
  else 0

def step (ω : Tape T R) (σ : Config T N) : ℝ :=
  D.entropy (posterior hab hH (Scan.post hab H P ω i) σ) -
  D.entropy (posterior hab hH (pre hab H P ω i) σ)

theorem increment_nonneg {Ω : Type} [TopologicalSpace Ω] (B : Channel Ω κ)
    (U V : Expectation Ω) : 0 ≤ B.increment U V := (B.rebase U).entropy_nonneg V

theorem proposed_nonneg (ω : Tape T R) (σ : Config T N) :
    0 ≤ proposed hab hH D P i ω σ := by
  unfold proposed
  split
  · exact increment_nonneg D _ _
  · exact le_rfl

theorem proposed_tame (ω : Tape T R) : Tame (proposed hab hH D P i ω) := by
  let X : Vertex T := Sum.inr (P.site i)
  let Q := pre hab H P ω i
  let Q' (σ : Config T N) := insert X (Q σ)
  have h : Record.Levels Q := levels_pre hab H P ω i hH
  have h' : Record.Levels Q' := by
    intro S
    have he : {σ | Q' σ = S} = ⋃ V : Finset (Vertex T), {σ | Q σ = V ∧ insert X V = S} := by
      ext σ
      simp [Q']
    rw [he]
    refine .iUnion fun V => ?_
    by_cases hv : insert X V = S
    · simpa only [hv, and_true] using h V
    · simp [hv]
  have ht := tame_mul (Variance.tame_test (measurableSet_accept hab H P ω i hH))
    (increment_tame hab hH D h h')
  simp only [ite_mul, one_mul, zero_mul] at ht
  exact ht

theorem step_tame (ω : Tape T R) : Tame (step hab hH D P i ω) :=
  tame_sub (entropy_tame hab hH D (levels_post hab H P ω i hH))
    (entropy_tame hab hH D (levels_pre hab H P ω i hH))

theorem proposed_past (ω ω' : Tape T R)
    (hw : ∀ j < i, P.bit ω j = P.bit ω' j) :
    proposed hab hH D P i ω' = proposed hab hH D P i ω := by
  funext σ
  obtain ⟨he,_,ha⟩ := earlier hab H P ω σ ω' σ i hw (fun _ _ => rfl)
  simp only [proposed, posterior, pre, he, ha]

theorem mean_step (ω : Tape T R) :
    mean H (step hab hH D P i ω) =
      if P.bit ω i then mean H (proposed hab hH D P i ω) else 0 := by
  have he := mean_increment hab hH D (adapted_pre hab H P ω i) (levels_pre hab H P ω i hH)
    (adapted_post hab H P ω i) (levels_post hab H P ω i hH) (pre_subset_post hab H P ω i)
  refine he.trans ?_
  by_cases hb : P.bit ω i = true
  · rw [ite_eq_left hb]
    refine congrArg (mean H) (funext fun σ => ?_)
    rw [proposed]
    simp only [posterior, post_eq, picked, hb, and_true]
    split <;> simp [Channel.increment_self]
  · have h (σ : Config T N) : Scan.post hab H P ω i σ = pre hab H P ω i σ := by
      simp [post_eq, picked, hb]
    simp only [ite_eq_right hb, posterior, h, Channel.increment_self]
    exact LayerBridge.Capacity.mean_const hH 0

theorem sum_step :
    ∑ ω, pathMass P.p ω * mean H (step hab hH D P i ω) =
      P.p (stage i) * ∑ ω, pathMass P.p ω * mean H (proposed hab hH D P i ω) := by
  simp only [mean_step]
  exact sum_pathMass_bit P i _ fun ω ω' hw => congrArg (mean H)
    (proposed_past hab hH D P i ω ω' hw)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise
end

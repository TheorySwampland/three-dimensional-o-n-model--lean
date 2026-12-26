module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Step.Rows
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Moment.Input

/-! The stopped weak estimates for the moving terms. The last step is
controlled with the same live masks as in the moment bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.ActiveFamily

open Matrix Finset Schatten Endpoint

variable {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V] {T : Schatten.Tree Ω}
  {K m : ℕ} {site : Fin K → V}
  {G : ActiveFamily T site m} {a b : ℝ} {I : V → Prop} {ω : Ω} {s : V → ℕ}

/-- The one-step comparison uses weak marks throughout. -/
structure Previous (G : ActiveFamily T site m) (ω : Ω) (t : ℕ) (ht : t ≤ (G.F ω).τ)
    (I : V → Prop) (a b : ℝ) : Prop where
  last : (G.F ω).τ ≤ t + 1
  nonneg : 0 ≤ a
  small : a ≤ 1/100
  bound : 0 ≤ b
  pair : gapTwo ((G.F ω).cut t ht) G.start I ≤ b
  triple : gapThree ((G.F ω).cut t ht) G.start I ≤ b
  rest : gapRest ((G.F ω).cut t ht) (G.γ ω) site G.start I ≤ b
  two : norm 4 (keep (fun _ y => I y) (Matrix.of ((G.F ω).two 0))) ≤ b
  three : startThree (G.F ω) I ≤ b
  one : G.err₁ I ω ≤ b
  second : G.err₂ I ω ≤ b
  short : ∀ {s}, Active site G.step G.start s → Short (G.F ω) s a
  four : ∀ {s}, Active site G.step G.start s →
    norm 2 (keep (fun p _ => I p.2) (rowsThree (G.F ω) s)) ≤ b

namespace Previous

variable {t : ℕ} {ht : t ≤ (G.F ω).τ} (H : G.Previous ω t ht I a b)

include H in
theorem first_tail (hs : Active site G.step G.start s) :
    a * norm 4 (keep (fun _ x => I x) (((G.F ω).tail t).rowOne s)) ≤ 9/100 * b := by
  have hb := H.bound
  rw [Flow.tail_first]
  refine (mul_le_mul_of_nonneg_left ((keep_rows _ _ _).trans
    (hs.rowOne (G.law.observed ω) ht H.last I)) H.nonneg).trans ?_
  have h₁ := mul_le_mul (root_gain_le G.small) (add_le_add H.pair H.two)
    (add_nonneg (root_nonneg _) (norm_nonneg _ _)) (by norm_num : (0:ℝ) ≤ 4)
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ H.one) H.nonneg).trans
    ((mul_le_mul_of_nonneg_right H.small (by positivity)).trans_eq (by ring))

include H in
theorem second_tail (hs : Active site G.step G.start s) :
    a * norm 4 (keep (fun _ x => I x.1) (((G.F ω).tail t).rowTwo s)) ≤ 9/100 * b := by
  have hb := H.bound
  rw [Flow.tail_second]
  refine (mul_le_mul_of_nonneg_left ((keep_rows _ _ _).trans
    (hs.rowTwo (G.law.observed ω) (G.law.symmetric ω) ht H.last I)) H.nonneg).trans ?_
  have h₁ := mul_le_mul (root_gain_le G.small) (add_le_add H.triple H.three)
    (add_nonneg (root_nonneg _) (startThree_nonneg _)) (by norm_num : (0:ℝ) ≤ 4)
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ H.second) H.nonneg).trans
    ((mul_le_mul_of_nonneg_right H.small (by positivity)).trans_eq (by ring))

include H in
theorem triple_stop : gapThree (G.F ω) G.start I ≤ 3*b := by
  have hb := H.bound
  refine le_trans (b := gapThree ((G.F ω).cut t ht) G.start I + 2*b) ?_
    (by linarith [H.triple])
  refine root_le (fun _ => norm_nonneg _ _) (by positivity) fun u => ?_
  have hs := (G.law.observed ω).sweep.active G.label G.count u
  refine (changeThree_step ht _ _).trans (add_le_add le_rfl ?_)
  refine (((H.short hs).tail t).three (H.small.trans (by norm_num)) I).trans ?_
  have h₁ := (Flow.last_three H.last _ I).trans (H.four hs)
  linarith only [h₁,H.first_tail hs,H.second_tail hs,hb]

include H in
theorem rest_stop : gapRest (G.F ω) (G.γ ω) site G.start I ≤ 9*b := by
  have hb := H.bound
  refine le_trans (b := gapRest ((G.F ω).cut t ht) (G.γ ω) site G.start I + 8*b) ?_
    (by linarith [H.rest])
  refine root_le (fun _ => norm_nonneg _ _) (by positivity) fun u => ?_
  have hs := (G.law.observed ω).sweep.active G.label G.count u
  refine (changeRest_step ht _ _ _ _).trans (add_le_add le_rfl ?_)
  refine (((H.short hs).tail t).rest _ _ _).trans ?_
  have h₁ := hs.rest (G.law.observed ω) (G.law.symmetric ω) I
  rw [← (show site = (fun k => (G.step.symm k).1) from funext G.read)] at h₁
  have h₂ : √G.l ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [G.small]⟩
  have h₃ := (Flow.last_rest H.last _ _ _ I).trans
    (h₁.trans (add_le_add (mul_le_mul h₂ H.triple_stop (root_nonneg _) zero_le_two) H.second))
  linarith only [h₃,H.first_tail hs,hb]

end Previous

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.ActiveFamily
end

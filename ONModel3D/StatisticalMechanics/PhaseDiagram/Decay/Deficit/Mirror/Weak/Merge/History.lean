module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Merge.Frame

/-! Extract the completed initial part of a merging history. The new layers keep every earlier edge and only increase the times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset MeasureTheory Cumulant
open Cumulant.Model (Param IsFace)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Merge (Levels)

variable {ι : Type} [DecidableEq ι] {x y : ι → Site} {A : Finset ι} {P : Param}
  {J t l : ℕ} {W X : ℝ} {s s' : State ι} {D : Finset (Finset (Option ι))}

variable [Fintype ι]

theorem past_first (h : Reach (switched P W J x A) 0 P.J (initial D) t s) (ht : J ≤ t) :
    ∃ u, Reach (Merge.frame (first P J W) x (Price.sides A)) 0 J (initial D) J u ∧
      (∀ i, u.time i ≤ s.time i) ∧ ∀ l ≤ J, s.edge l = u.edge l := by
  induction h with
  | start =>
    have hj : J = 0 := by omega
    subst J
    exact ⟨_,.start,fun _ => le_rfl,fun _ _ => rfl⟩
  | @step t s s' _ _ hs ih =>
    obtain ⟨u,hu,ha,hb⟩ := ih ht
    refine ⟨u,hu,fun i => by rw [step_time hs]; exact ha i,fun l hl => ?_⟩
    rw [Count.Step.edge hs,record,Function.update_of_ne (by omega),hb _ hl]
  | @next t s h _ hn ih =>
    rcases lt_or_ge t J with h₀|h₀
    · have he : J = t+1 := by omega
      subst J
      refine ⟨_,.next (early h h₀) h₀ (fun C i j hc => hn C i j
        ((close_iff _ _ _ _).mpr hc)),?_,?_⟩
      · rw [update_first _ le_rfl]
        exact fun _ => le_rfl
      · exact fun _ _ => rfl
    obtain ⟨u,hu,ha,hb⟩ := ih h₀
    refine ⟨u,hu,fun i => ?_,hb⟩
    simp only [State.update]
    split
    · exact (time_le hu i).trans (by omega)
    exact ha _

theorem first_history (hy : Merge.Aligned (first P J W) x y (Price.sides A))
    (hn : ∀ C ∈ D, none ∉ C)
    (h : Reach (switched P W J x A) 0 P.J (initial D) t s) :
    ∃ u, Reach (Model.frame (first P J W) y ∅) 0 J (initial D) (min t J) u ∧
      (∀ i, u.time i ≤ s.time i) ∧ ∀ l ≤ J, s.edge l = u.edge l := by
  rcases lt_or_ge t J with ht|ht
  · rw [min_eq_left ht.le]
    exact ⟨_,hy.history hn (early h ht),fun _ => le_rfl,fun _ _ => rfl⟩
  obtain ⟨u,hu,ha,hb⟩ := past_first h ht
  rw [min_eq_right ht]
  exact ⟨u,hy.history hn hu,ha,hb⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end

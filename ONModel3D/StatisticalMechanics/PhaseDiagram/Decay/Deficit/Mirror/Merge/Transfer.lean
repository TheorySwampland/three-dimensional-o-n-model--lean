module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Separate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Crowd

/-! Transfer of the history to auxiliary positions. At these positions the groups are
far apart in every lattice projection, so the ordinary charging theorem applies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge

open Finset
open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Cumulant (ball)
open Cumulant.Model (sites IsFace ht_ball)

variable {ι : Type} [DecidableEq ι] {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x : ι → Site} {X : ι → SpinConfiguration N → ℝ} {B : ι → ℝ}
  {D U : Finset ι} {i : ι} {r g v K : ℕ} {n : Normal}

open Cumulant (Near Close State Reach initial Step)
open Cumulant.Model (Param Apart)

variable {P : Param} {L : ι → List (Finset ι)} {y : ι → Site}

/-- The close pairs are unchanged, the within-group differences are unchanged, and every
other pair is separated along all nine directions. -/
structure Aligned (P : Param) (x y : ι → Site) (L : ι → List (Finset ι)) : Prop where
  near : ∀ l, 1 ≤ l → l ≤ P.J → ∀ i j,
    Near ((P.M:ℝ)^l) (x i) (x j) ↔ Near ((P.M:ℝ)^l) (y i) (y j)
  same : ∀ i j, shares L i j → x i - x j = y i - y j
  apart : ∀ l, 1 ≤ l → l ≤ P.J → ∀ i j, ¬ shares L i j → ∀ n : Normal, IsFace n →
    P.gap l ≤ |((n.ht (y i) - n.ht (y j) : ℤ) : ℝ)|

namespace Aligned

variable {s s' : State ι} {l : ℕ} {C : Finset (Option ι)}

omit [DecidableEq ι] in
theorem free_iff (h : Aligned P x y L) (hl : 1 ≤ l) (hj : l ≤ P.J) (hc : none ∉ C) :
    free P x L l C i ↔ Apart y ∅ (P.gap l) C i := by
  constructor
  · rintro ⟨_,n,hn,he⟩
    refine ⟨n,hn,fun j hji hjC => ?_,fun he => absurd he hc⟩
    by_cases hs : shares L i j
    · rw [← map_sub, ← h.same i j hs, map_sub]
      exact he j hji hjC hs
    · exact h.apart l hl hj i j hs n hn
  · rintro ⟨n,hn,he,_⟩
    refine ⟨hc,n,hn,fun j hji hjC hs => ?_⟩
    rw [← map_sub, h.same i j hs, map_sub]
    exact he j hji hjC

omit [DecidableEq ι] in
theorem close_iff (h : Aligned P x y L) (hl : 1 ≤ l) (hj : l ≤ P.J) (s : State ι)
    (C : Finset (Option ι)) (i j : ι) :
    Close (frame P x L) l s C i j ↔ Close (Cumulant.Model.frame P y ∅) l s C i j := by
  exact ⟨fun hc => ⟨hc.mem,hc.left,hc.right,hc.ne,trivial,(h.near l hl hj i j).1 hc.near,hc.time⟩,
    fun hc => ⟨hc.mem,hc.left,hc.right,hc.ne,trivial,(h.near l hl hj i j).2 hc.near,hc.time⟩⟩

theorem step (h : Aligned P x y L) (hl : 1 ≤ l) (hj : l ≤ P.J)
    (e : Step (frame P x L) l s s') : Step (Cumulant.Model.frame P y ∅) l s s' := by
  cases e with
  | last hc he => exact .last ((h.close_iff hl hj _ _ _ _).1 hc) he
  | merge hc he => exact .merge ((h.close_iff hl hj _ _ _ _).1 hc) he
  | split hc he => exact .split ((h.close_iff hl hj _ _ _ _).1 hc) he

omit [DecidableEq ι] in
theorem update (h : Aligned P x y L) (hl : 1 ≤ l) (hj : l ≤ P.J)
    (hc : ∀ C ∈ s.blocks, none ∉ C) :
    s.update (frame P x L) l = s.update (Cumulant.Model.frame P y ∅) l := by
  have hfree (i : ι) : State.Free (frame P x L) l s i ↔ State.Free (Cumulant.Model.frame P y ∅) l s i :=
    exists_congr fun C => and_congr_right fun hC => and_congr_right fun _ =>
      h.free_iff hl hj (hc C hC)
  refine State.ext rfl (funext fun i => ?_) rfl
  by_cases ht : State.Free (frame P x L) l s i
  · simp only [State.update, ite_eq_left ht, ite_eq_left ((hfree i).1 ht)]
  · simp only [State.update, ite_eq_right ht, ite_eq_right (mt (hfree i).2 ht)]

theorem history (h : Aligned P x y L) {D : Finset (Finset (Option ι))}
    (hD : ∀ C ∈ D, none ∉ C) (e : Reach (frame P x L) 0 P.J (initial D) l s) :
    Reach (Cumulant.Model.frame P y ∅) 0 P.J (initial D) l s := by
  induction e with
  | start => exact .start
  | step _ hj k ih => exact .step ih hj (h.step (by omega) hj k)
  | @next t s e hj hn ih =>
    rw [h.update (by omega) hj (Cumulant.Count.none_reach hD e)]
    exact .next ih hj fun C i j hc => hn C i j ((h.close_iff (by omega) hj _ _ _ _).2 hc)

end Aligned

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge
end

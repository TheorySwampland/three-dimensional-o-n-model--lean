module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Merge.Renew

/-! Disjoint cuts force distinct updates even when they belong to the same cumulant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset MeasureTheory Cumulant
open Cumulant.Model (Param IsFace)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Merge (Levels)

variable {ι : Type} [DecidableEq ι] {x y : ι → Site} {A : Finset ι} {P : Param}
  {J t l : ℕ} {W X : ℝ} {s s' : State ι} {D : Finset (Finset (Option ι))}

variable {L S : ℝ} {d : ℕ}

/-- Every set meeting all the crossed clusters must contain d sites. -/
def Marks (x : ι → Site) (L S : ℝ) (d : ℕ) : Prop :=
  ∀ Q : Finset ι, (∀ U, Cross x L S U → ∃ i ∈ U, i ∈ Q) → d ≤ #Q

omit [DecidableEq ι] in
theorem marks {α : Type} [Fintype α] (U : α → Finset ι) (hc : ∀ a, Cross x L S (U a))
    (hd : ∀ a b i, i ∈ U a → i ∈ U b → a = b) : Marks x L S (Fintype.card α) := by
  intro Q hq
  choose f hf he using fun a => hq _ (hc a)
  let g := fun a => (⟨f a,he a⟩ : ↥Q)
  have hg : Function.Injective g := by
    intro a b e
    have h : f a = f b := congrArg Subtype.val e
    exact hd a b (f b) (h ▸ hf a) (hf b)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hg

omit [DecidableEq ι] in
theorem Marks.exists_cross (h : Marks x L S d) (hd : 0 < d) : ∃ U, Cross x L S U := by
  by_contra hn
  have := h ∅ (fun U hu => False.elim (hn ⟨U,hu⟩))
  simp at this
  omega

variable [Fintype ι]

omit [DecidableEq ι] in
theorem Marks.card (h : Marks x L S d) : d ≤ Fintype.card ι := by
  rw [← card_univ]
  exact h univ fun U hu => hu.within.imp fun _ hi => ⟨hi,mem_univ _⟩

def latest (s : State ι) (t : ℕ) := univ.filter fun i => s.time i = t

theorem Cross.recent {U : Finset ι} (h : Cross x P.L S U) (hp : P.Fits)
    (hl : Levels P.M P.L P.J) (he : P.ε ≤ 1/2)
    (hr : Reach (switched P W J x A) 0 P.J (initial (whole ι)) t s)
    (hj : J < t) (hs : S ≤ (P.M:ℝ)^t) : ∃ i ∈ U, i ∈ latest s t := by
  induction hr with
  | start => omega
  | step _ _ hstep ih =>
    obtain ⟨i,hi,ht⟩ := ih hj hs
    exact ⟨i,hi,mem_filter.mpr ⟨mem_univ _,(congrFun (step_time hstep) i).trans (mem_filter.mp ht).2⟩⟩
  | @next t s h' ht hc _ =>
    obtain ⟨i,hi,hf⟩ := h.renew hp hl he h' ht hj hs hc
    exact ⟨i,hi,mem_filter.mpr ⟨mem_univ _,by simp only [State.update,ite_eq_left hf]⟩⟩

theorem Marks.latest (h : Marks x P.L S d) (hp : P.Fits) (hl : Levels P.M P.L P.J)
    (he : P.ε ≤ 1/2) (hr : Reach (switched P W J x A) 0 P.J (initial (whole ι)) t s)
    (hj : J < t) (hs : S ≤ (P.M:ℝ)^t) : d ≤ #(Weak.latest s t) :=
  h _ fun _ hu => hu.recent hp hl he hr hj hs

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end

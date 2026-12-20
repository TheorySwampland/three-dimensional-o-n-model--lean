module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Move
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Separation.Hausdorff

/-! To break a coordinate tie, move one side of a strict diagonal gap.
The diagonal choice follows NonzeroQFT.RegularityReachability in the
pinned dependency at 556d5061f6ba8ddf87e684cc077620ae24f5ca06.
Taking a sufficiently small positive step preserves every coordinate
inequality already present. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open QFTInfra.Foundation Filter
open scoped Topology

variable {n : ℕ} {P : Config 2 n → Prop} {x : Config 2 n}

theorem GapInvariant.constantNear_of_move (hp : GapInvariant P)
    {w : Normal} {s : Finset (Fin n)} {t : ℝ}
    (hg : gap w s x) (ht : gap w s (move w s t x))
    (hc : ConstantNear P (move w s t x)) : ConstantNear P x := by
  have hm := (continuous_move w s t).tendsto x
  filter_upwards [gap_near hg, hm.eventually (gap_near ht), hm.eventually hc] with y hy hy' he
  exact (hp w s t y hy hy').trans (he.trans (hp w s t x hg ht).symm)

/-- Record the equalities at all coordinates. The diagonal triples stay
fixed, and each step removes at least one off-diagonal triple. -/
private def ties (x : Config 2 n) : Finset (Fin 3 × Fin n × Fin n) :=
  Finset.univ.filter fun p => x p.2.1 p.1 = x p.2.2 p.1

private theorem mem_ties (x : Config 2 n) (i : Fin 3) (a b : Fin n) :
    (i,a,b) ∈ ties x ↔ x a i = x b i := by simp [ties]

private theorem ties_near (x : Config 2 n) : ∀ᶠ y in 𝓝 x, ties y ⊆ ties x := by
  have h : ∀ᶠ y in 𝓝 x, ∀ (i : Fin 3) (a b : Fin n), x a i ≠ x b i → y a i ≠ y b i := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun a =>
      eventually_all.mpr fun b => eventually_all.mpr fun hab => ?_
    exact (isOpen_ne_fun ((continuous_apply i).comp (continuous_apply a))
      ((continuous_apply i).comp (continuous_apply b))).mem_nhds hab
  filter_upwards [h] with y hy
  rintro ⟨i,a,b⟩ ha
  rw [mem_ties] at ha ⊢
  exact of_not_not fun hne => hy i a b hne ha

private theorem fewer_ties {i j : Fin 3} {a b : Fin n}
    (hi : x a i = x b i) (hj : x a j < x b j) :
    ∃ w s t, gap w s x ∧ gap w s (move w s t x) ∧ ties (move w s t x) ⊂ ties x := by
  have hij : i ≠ j := by rintro rfl; exact hj.ne hi
  let w := Normal.diagonal i j hij
  let s := Finset.univ.filter fun k => w.level (x a) < w.level (x k)
  have hs (k : Fin n) : k ∈ s ↔ w.level (x a) < w.level (x k) := by simp [s]
  have ha : a ∉ s := by simp [hs]
  have hb : b ∈ s := (hs b).mpr (by simp [w,Normal.level,hi,hj])
  have hg : gap w s x := by
    intro k hk l hl
    exact lt_of_le_of_lt (le_of_not_gt (mt (hs k).mpr hk)) ((hs l).mp hl)
  have ht : Tendsto (fun t => move w s t x) (𝓝[>] 0) (𝓝 x) := by
    simpa only [move_zero] using ((continuous_move_time w s x).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht₀,hg',hsub⟩ := (hp.and (ht.eventually ((gap_near hg).and (ties_near x)))).exists
  refine ⟨w,s,t,hg,hg',(Finset.ssubset_iff_of_subset hsub).mpr
    ⟨(i,a,b), (mem_ties _ _ _ _).mpr hi, ?_⟩⟩
  rw [mem_ties]
  simp [move,ha,hb,w,Normal.vector,hi,hij,ht₀.ne']

private theorem untie_step (hx : Function.Injective x) (hu : ¬ Untied x) :
    ∃ w s t, gap w s x ∧ gap w s (move w s t x) ∧ ties (move w s t x) ⊂ ties x := by
  obtain ⟨i,hi⟩ := not_forall.mp hu
  obtain ⟨a,b,hab,hne⟩ := Function.not_injective_iff.mp hi
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (hx.ne hne)
  rcases lt_or_gt_of_ne hj with h | h
  · exact fewer_ties hab h
  · exact fewer_ties hab.symm h

theorem GapInvariant.constantNear (hp : GapInvariant P)
    (h : ∀ x, Untied x → ConstantNear P x) {x : Config 2 n} (hx : Function.Injective x) :
    ConstantNear P x := by
  induction hs : ties x using Finset.strongInductionOn generalizing x with | _ s ih
  subst s
  by_cases hu : Untied x
  · exact h x hu
  obtain ⟨w,S,t,hg,ht,hsub⟩ := untie_step hx hu
  refine hp.constantNear_of_move hg ht (ih _ hsub ?_ rfl)
  intro a b he
  apply hx
  funext i
  exact (mem_ties _ _ _ _).mp (hsub.1 ((mem_ties _ _ _ _).mpr (congrFun he i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end

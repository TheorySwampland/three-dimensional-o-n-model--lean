module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Bundle.Plan

/-! Restricting a physical insertion plan to the union of any collection of blocks containing the retained endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Bundle

open Finset

open Finish (Pieces active mem_active subset_active)
open Price renaming coarse → cutTo

variable {ι : Type} [DecidableEq ι] {D A C H U P : Finset ι} {π : Finpartition D}

open Mirror.Insert (Rule)
open Sheet (Motion Incidence)
open Touch (Choice)
open Signed (Track)
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {Λ α : Type} [Fintype Λ] [DecidableEq Λ] [DecidableEq α]
  {R : Rule Λ α} {M : Motion R} {hit : Λ → Finset ι}
  {x : Choice R → ι → Site} {o : Choice R} {v : Normal}
  {L V : Λ → ℤ} {r g : ℕ} {p : ℤ}

theorem Plan.link (h : Plan M hit D A H x o v L V p r g) (hh : H ⊆ U) :
    Touch.Link M (fun a => cutTo (hit a) U) (run U H x o) := by
  have hd : ∀ a b, a ≠ b → Disjoint (cutTo (hit a) U) (cutTo (hit b) U) :=
    fun a b he => disjoint_left.2 fun _ hk hj => disjoint_left.1 (h.disjoint a b he)
      (Price.mem_coarse.1 hk) (Price.mem_coarse.1 hj)
  refine ⟨hd,h.restrict hh,fun z k hk => ?_⟩
  obtain ⟨a,ha⟩ := h.cover _ (Price.mem_coarse.1 hk)
  have hm : some k ∈ Touch.legs (fun a => cutTo (hit a) U) a :=
    mem_map_of_mem _ (Price.mem_coarse.2 ha)
  rw [Touch.vector_eq (Touch.legs_disjoint hd) hm]
  exact h.move z a k ha

theorem Plan.route (h : Plan M hit D A H x o v L V p r g) (hh : H ⊆ U) (hu : U ⊆ D) :
    Corridor.Route M (fun a => cutTo (hit a) U) (run U H x o) v L V r := by
  refine ⟨h.link hh,⟨h.order,h.size,h.pos,h.interval,?_,h.apart,?_⟩,h.face,?_,?_,h.small,h.range⟩
  · exact fun a k hk => h.contain a _ (Price.mem_coarse.1 hk)
  · exact fun z a k hk => h.other z a k (hu k.2) (mt Price.mem_coarse.2 hk)
  · exact fun z k hk => h.fixed z k (hu k.2) (mt Price.mem_coarse.2 hk)
  · intro k hk
    obtain ⟨a,ha⟩ := h.cover _ (Price.mem_coarse.1 hk)
    exact ⟨a,Price.mem_coarse.2 ha⟩

theorem Plan.front_eq (h : Plan M hit D A H x o v L V p r g) (hu : U ⊆ D) :
    Corridor.front (run U H x o) p = cutTo A U := by
  ext k
  rw [Corridor.front,mem_union,Corridor.mem_positive,Price.mem_coarse]
  change p ≤ x o k 0 ∨ k ∈ cutTo H U ↔ k.val ∈ A
  rw [Price.mem_coarse]
  by_cases hk : k.val ∈ H
  · simp [hk,h.front hk]
  · obtain ⟨h₁,h₂⟩ := h.gap _ (mem_sdiff.2 ⟨hu k.2,hk⟩)
    have := h.positive
    by_cases ha : k.val ∈ A
    · exact iff_of_true (.inl (by have := h₁ ha; omega)) ha
    · exact iff_of_false (not_or.2 ⟨by have := h₂ ha; omega,hk⟩) ha

theorem Plan.openPair (h : Plan M hit D A H x o v L V p r g) (U : Finset ι)
    {l : ℝ} {J : ℕ} (hs : 1 ≤ J → l^J ≤ (r:ℝ)) :
    Corridor.OpenPair (run U H x o) (fun a => cutTo (hit a) U) l J := by
  intro hJ a k hk j hj hne hn
  exact h.wide a _ (Price.mem_coarse.1 hk) _ (Price.mem_coarse.1 hj)
    (fun he => hne (Subtype.ext he)) (fun c => (hn c).trans (hs hJ))

open MeasureTheory
variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

omit [DecidableEq α] in
theorem initial_eq (π : Finpartition D) (H : Finset ι) (x : Choice R → ι → Site) (o : Choice R) :
    (run (core π H) H x o).initial i j ν (family π H) =
      moving i j ν π H x (fun z => ∏ l, R.weight l (z.val l)) := by
  exact sum_congr rfl fun z _ => congrArg (fun t => (∏ l, R.weight l (z.val l)) * t)
    (prod_family π H (x z))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Bundle
end

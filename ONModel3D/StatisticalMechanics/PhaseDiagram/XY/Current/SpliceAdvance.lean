module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SpliceRoute

/-! To extend a route by one lattice bond, insert a two-edge excursion
and swap its outward departure with the current mark. The return
departure at the far end is the new mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

namespace Splice

variable {ω ν τ ξ : Network} {p q x r s : Address}

/-- Exactly one additional predecessor lies before the old past. -/
theorem Route.past_step (h : Route ω p q ν x) (g : Excursion ν τ r s)
    (hsw : ∀ z, IsAt τ false z → predecessor ξ z = predecessor τ (Equiv.swap x r z)) :
    predecessor ξ s = r ∧
    ∀ n : ℕ, (predecessor ξ)^[n+2] s = (predecessor ν)^[n+1] x := by
  have hsx : s ≠ x := fun he => g.fresh_back (he.symm ▸ h.at_mark)
  have hs : predecessor ξ s = r := by
    rw [hsw s g.back,Equiv.swap_apply_of_ne_of_ne hsx g.distinct.symm,g.forward]
  refine ⟨hs,?_⟩
  intro n
  induction n with
  | zero =>
    change predecessor ξ (predecessor ξ s) = predecessor ν x
    rw [hs,hsw r g.out,Equiv.swap_apply_right,g.pred _ h.at_mark]
  | succ n ih =>
    have hz := h.occupied_prev (n+1)
    have hzr : (predecessor ν)^[n+1] x ≠ r := fun he => g.fresh_out (he ▸ hz)
    rw [Function.iterate_succ_apply' (predecessor ξ) (n+2),
      Function.iterate_succ_apply' (predecessor ν) (n+1),ih,
      hsw _ (g.keep _ hz),Equiv.swap_apply_of_ne_of_ne (h.avoids n).1 hzr,g.pred _ hz]

theorem Route.advance (h : Route ω p q ν x) (hq : IsAt ω false q) (i : Side) :
    ∃ (ξ : Network) (s : Address), s.1 = x.1 + displacement i ∧ Route ω p q ξ s := by
  obtain ⟨τ,r,s,hr,hs,g⟩ := excursion_side h.change.1 x.1 i
  obtain ⟨ξ,hξ,he,hsw⟩ := exchange g.change.1 (g.keep x h.at_mark) g.out hr.symm
  have ex := Extension.of_eq hξ he
  obtain ⟨hstep,hpast⟩ := h.past_step g hsw
  have ho : Extension ω ξ := (h.toExtension.trans g.toExtension).trans ex
  refine ⟨ξ,s,hs,ho,ex.keep s g.back,?_,?_,?_,?_⟩
  · intro z hz _ hzs
    exact g.fresh_back (hzs ▸ h.keep z hz)
  · intro z hz hzp
    have hν := h.keep z hz
    have hzr : z ≠ r := fun hzr => g.fresh_out (hzr ▸ hν)
    rw [hsw _ (g.keep z hν),Equiv.swap_apply_of_ne_of_ne (h.original z hz hzp) hzr,
      g.pred _ hν,h.unchanged z hz hzp]
  · obtain ⟨d,hd⟩ := h.past
    refine ⟨d+1,?_⟩
    intro n
    exact (hpast (n+d)).trans (hd n)
  · intro n
    cases n with
    | zero =>
      rw [Function.iterate_one,hstep]
      exact ⟨g.distinct,fun heq => g.fresh_out (heq.symm ▸ h.keep q hq)⟩
    | succ n =>
      rw [hpast n]
      exact ⟨fun heq => g.fresh_back (heq ▸ h.occupied_prev (n+1)),(h.avoids n).2⟩

theorem route_to (h : Admissible ω) (hp : InfiniteOrbit ω p) (hq : IsAt ω false q)
    (hn : ¬SameOrbit ω p q) (y : Site) :
    ∃ (ν : Network) (x : Address), x.1 = y ∧ Route ω p q ν x := by
  refine walk_sites (fun z => ∃ (ν : Network) (x : Address), x.1 = z ∧ Route ω p q ν x)
    p.1 y ⟨ω,p,rfl,Route.start h hp hn⟩ ?_
  rintro _ i ⟨ν,x,rfl,hx⟩
  exact hx.advance hq i

end Splice

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end

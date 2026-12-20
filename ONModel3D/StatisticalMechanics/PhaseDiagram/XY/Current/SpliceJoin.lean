module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SpliceAdvance

/-! Splice the past of one doubly infinite orbit to the future of a
different one. The final switch takes place at the second departure,
and all intermediate old copy numbers, even at repeated visits, survive.
The common-average conclusion uses only stability of the averaging
event under admissible finite replacements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter

namespace Splice

variable {ω ν τ : Network} {p q x : Address}

theorem Route.past_end (h : Route ω p q ν x) (hq : IsAt ω false q)
    (hsw : ∀ z, IsAt ν false z → predecessor τ z = predecessor ν (Equiv.swap x q z))
    (n : ℕ) : (predecessor τ)^[n+1] q = (predecessor ν)^[n+1] x := by
  induction n with
  | zero =>
    rw [Function.iterate_one,Function.iterate_one,hsw q (h.keep q hq),Equiv.swap_apply_right]
  | succ n ih =>
    rw [Function.iterate_succ_apply' (predecessor τ) (n+1),ih,hsw _ (h.occupied_prev (n+1)),
      Equiv.swap_apply_of_ne_of_ne (h.avoids n).1 (h.avoids n).2,
      Function.iterate_succ_apply' (predecessor ν) (n+1)]

theorem Route.future_end (h : Route ω p q ν x) (hv : Valid ω)
    (hq : InfiniteOrbit ω q) (hn : ¬SameOrbit ω p q)
    (hsw : ∀ z, IsAt ν false z → predecessor τ z = predecessor ν (Equiv.swap x q z))
    (n : ℕ) : (successor τ)^[n] q = (successor ω)^[n] q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let z := (successor ω)^[n+1] q
    have horb : SameOrbit ω q z := sameOrbit_iterate_next hv hq.1 (n+1)
    have hzp : z ≠ p := fun he => hn (he ▸ horb.symm)
    have hzx := h.original z horb.2.1 hzp
    have hzq : z ≠ q := next_ne hq n
    have he : predecessor τ z = predecessor ω z := by
      rw [hsw _ (h.keep _ horb.2.1),Equiv.swap_apply_of_ne_of_ne hzx hzq,
        h.unchanged z horb.2.1 hzp]
    apply (stepPerm τ).symm.injective
    change predecessor τ ((successor τ)^[n+1] q) = predecessor τ z
    rw [he,Function.iterate_succ_apply',predecessor_successor,ih]
    unfold z
    rw [Function.iterate_succ_apply',predecessor_successor]

theorem Route.finish (h : Route ω p q ν x) (hv : Valid ω)
    (hp : IsAt ω false p) (hq : InfiniteOrbit ω q)
    (hn : ¬SameOrbit ω p q) (hs : x.1 = q.1) :
    ∃ τ : Network, IsReplacement ω τ ∧ JoinsTails ω p q τ q := by
  obtain ⟨τ,hτ,he,hsw⟩ := exchange h.change.1 h.at_mark (h.keep q hq.1) hs
  have hg := h.toExtension.trans (Extension.of_eq hτ he)
  obtain ⟨d,hd⟩ := h.past
  refine ⟨τ,hg.change,hg.keep q hq.1,1,d+1,0,0,?_,?_⟩
  · refine Eventually.of_forall fun n => ?_
    rw [← Nat.add_assoc n d 1,h.past_end hq.1 hsw,hd]
    exact congrArg (fun a => (reading a : ℝ))
      (hg.read _ (sameOrbit_iterate_prev hv hp (n+1)).2.1).symm
  · refine Eventually.of_forall fun n => ?_
    rw [Nat.add_zero,h.future_end hv hq hn hsw]
    exact congrArg (fun a => (reading a : ℝ))
      (hg.read _ (sameOrbit_iterate_next hv hq.1 n).2.1).symm

end Splice

/-- Only finitely many internal bonds and vertex matchings need change. -/
theorem joinsTails_replacement (ω : Network) (h : Admissible ω) (p q : Address)
    (hp : InfiniteOrbit ω p) (hq : InfiniteOrbit ω q) (hn : ¬SameOrbit ω p q) :
    ∃ ω' w, IsReplacement ω ω' ∧ JoinsTails ω p q ω' w := by
  obtain ⟨ν,x,hx,hr⟩ := Splice.route_to h hp hq.1 hn q.1
  obtain ⟨τ,hτ,hj⟩ := hr.finish h.1 hp.1 hq hn hx
  exact ⟨τ,q,hτ,hj⟩

theorem commonInfiniteAverage_of_replacements {ω : Network} (h : Admissible ω)
    (ha : ∀ ω', IsReplacement ω ω' → AllOrbitAverages ω') : CommonInfiniteAverage ω := by
  apply commonInfiniteAverage_of_joins
  intro p q hp hq hn
  obtain ⟨ω',w,hr,hj⟩ := joinsTails_replacement ω h p q hp hq hn
  exact ⟨ω',w,hj,ha ω' hr⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end

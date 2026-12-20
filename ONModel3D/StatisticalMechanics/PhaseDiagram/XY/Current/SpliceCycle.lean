module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SpliceTwin

/-! Every adjacent pair of sites admits a fresh two-step excursion on
copies with equal first and second directions. The elementary extension
records its effect on every original departure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

namespace Splice

variable {ω ν : Network} {p q : Address}

structure Extension (ω ν : Network) : Prop where
  change : IsReplacement ω ν
  keep : ∀ p, IsAt ω false p → IsAt ν false p
  read : ∀ p, IsAt ω false p → copyAt ν p = copyAt ω p

theorem Extension.refl (h : Admissible ω) : Extension ω ω :=
  ⟨IsReplacement.refl h,fun _ hp => hp,fun _ _ => rfl⟩

theorem Extension.trans {τ : Network} (h : Extension ω ν) (h' : Extension ν τ) :
    Extension ω τ :=
  ⟨h.change.trans h'.change,fun r hr => h'.keep r (h.keep r hr),
    fun r hr => (h'.read r (h.keep r hr)).trans (h.read r hr)⟩

theorem Extension.of_eq (h : IsReplacement ω ν) (he : ν.1 = ω.1) : Extension ω ν := by
  refine ⟨h,?_,?_⟩
  · intro r hr
    rwa [IsAt,he]
  · intro r _
    rw [copyAt,he]
    rfl

/-- The two new departures form a separate orbit before the switch. -/
structure Excursion (ω ν : Network) (r s : Address) : Prop extends Extension ω ν where
  pred : ∀ z, IsAt ω false z → predecessor ν z = predecessor ω z
  out : IsAt ν false r
  back : IsAt ν false s
  fresh_out : ¬IsAt ω false r
  fresh_back : ¬IsAt ω false s
  distinct : r ≠ s
  forward : predecessor ν s = r
  reverse : predecessor ν r = s

theorem Excursion.symm (h : Excursion ω ν p q) : Excursion ω ν q p :=
  ⟨h.toExtension,h.pred,h.back,h.out,h.fresh_back,h.fresh_out,h.distinct.symm,h.reverse,h.forward⟩

theorem site_of_reference (e : LatticeBond) (k : ℕ) :
    (cross (referenceAt e k)).1 = target e := rfl

theorem fresh_pair (ω : Network) (e : LatticeBond) :
    Fresh ω e (referenceAt e (ω.1 e).1) ∧
    Fresh ω e (cross (referenceAt e ((ω.1 e).1 + 1))) := by
  refine ⟨⟨rfl,.inl rfl⟩,⟨?_,.inr rfl⟩⟩
  exact sideBond_other e.1 (e.2,true)

theorem new_out (ω : Network) (e : LatticeBond) (w : Site → SitePair) :
    IsAt (extendAt ω e,w) false (referenceAt e (ω.1 e).1) := by
  refine (isAt_false_iff _ _).mpr ⟨(fresh_pair ω e).1.exists_copy w,?_⟩
  change (tapeEntry (extendAt ω e e) (ω.1 e).1).1 = true
  rw [extendAt_self,extendTape_first]

theorem new_back (ω : Network) (e : LatticeBond) (w : Site → SitePair) :
    IsAt (extendAt ω e,w) false (cross (referenceAt e ((ω.1 e).1 + 1))) := by
  refine (isAt_false_iff _ _).mpr ⟨(fresh_pair ω e).2.exists_copy w,?_⟩
  rw [copyAt_cross]
  change (tapeEntry (extendAt ω e e) ((ω.1 e).1 + 1)).1 = false
  rw [extendAt_self,extendTape_second]

theorem add_cycle (h : Admissible ω) (e : LatticeBond) :
    ∃ (ν : Network) (r s : Address), r.1 = e.1 ∧ s.1 = target e ∧ Excursion ω ν r s := by
  let r := referenceAt e (ω.1 e).1
  let t := referenceAt e ((ω.1 e).1 + 1)
  let s := cross t
  have he : ∀ d ∉ internalBonds {e.1,target e}, extendAt ω e d = ω.1 d := by
    intro d hd
    apply extendAt_other
    rintro rfl
    exact hd (mem_internal.mpr (by simp))
  have hf (x c) : siteFlux (siteTape x (extendAt ω e)) c = 0 :=
    (siteFlux_extendAt ω e x c).trans (h.2 x c)
  obtain ⟨w,hv,hp⟩ := realize h.1 _ _ he hf (partner_addPair h.1 e) (addPair_out ω e)
  let ν : Network := (extendAt ω e,w)
  have hr : Fresh ω e r := (fresh_pair ω e).1
  have hs : Fresh ω e s := (fresh_pair ω e).2
  have hex : Extension ω ν :=
    ⟨hv,fun _ hz => isAt_extendAt e w hz,fun _ hz => copyAt_extendAt e w hz.copyExists⟩
  refine ⟨ν,r,s,rfl,rfl,hex,?_,new_out ω e w,new_back ω e w,fun hh =>
    hr.not_old hh.copyExists,fun hh => hs.not_old hh.copyExists,?_,?_,?_⟩
  · intro z hz
    change cross (pairAddress w z) = _
    rw [hp false z (isAt_extendAt e _ hz),addPair_old e hz]
    rfl
  · intro hrs
    have heq : (ω.1 e).1 = (ω.1 e).1 + 1 := congrArg (fun z : Address => z.2.2) hrs
    omega
  · have htw : twin (ω.1 e).1 s = cross r := by
      unfold s r t
      simp only [cross,referenceAt,otherIndex,twin,Equiv.swap_apply_right]
    change cross (pairAddress w s) = r
    rw [hp false s (new_back ω e _),hs.addPair_eq,htw,cross_involutive r]
  · have htw : twin (ω.1 e).1 r = t := by
      unfold r t
      simp only [referenceAt,twin,Equiv.swap_apply_left]
    change cross (pairAddress w r) = s
    rw [hp false r (new_out ω e _),hr.addPair_eq,htw]

theorem excursion_side (h : Admissible ω) (x : Site) (i : Side) :
    ∃ (ν : Network) (r s : Address), r.1 = x ∧ s.1 = x + displacement i ∧ Excursion ω ν r s := by
  obtain ⟨ν,r,s,hr,hs,hc⟩ := add_cycle h (sideBond x i)
  rcases i with ⟨i,b⟩
  cases b
  · refine ⟨ν,s,r,?_,?_,hc.symm⟩
    · simpa [target,sideBond] using hs
    · simpa [sideBond,displacement,sub_eq_add_neg] using hr
  · exact ⟨ν,r,s,hr,hs,hc⟩

end Splice

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end

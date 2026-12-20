module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelStepOrbitEvent
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.PalmNetwork

/-! Reversing the first orientation of specified copies preserves the
second orientation, all multiplicities and every partner map. Compatibility
is preserved when each pair has matching reversal decisions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

theorem cross_successor (ω : Network) :
    Function.Semiconj cross (successor ω) (predecessor ω) := fun _ => rfl

theorem cross_predecessor (ω : Network) :
    Function.Semiconj cross (predecessor ω) (successor ω) := by
  intro p
  change cross (cross (pairAddress ω.2 p)) = pairAddress ω.2 (cross (cross p))
  rw [cross_involutive (pairAddress ω.2 p),cross_involutive p]

def referenceAt (e : LatticeBond) (k : ℕ) : Address := (e.1,((e.2,true),k))

theorem referenceAt_sideBond (p : Address) :
    referenceAt (sideBond p.1 p.2.1) p.2.2 = if p.2.1.2 then p else cross p := by
  rcases p with ⟨x,⟨i,b⟩,k⟩
  cases b <;> simp [referenceAt,sideBond,cross,displacement,otherIndex,otherSide,sub_eq_add_neg]

def turnTape (m : ℕ → Bool) (u : BondTape) : BondTape :=
  ⟨u.1,fun j => if m j.val then turn (u.2 j) else u.2 j⟩

theorem turnTape_involutive (m : ℕ → Bool) : Function.Involutive (turnTape m) := by
  rintro ⟨n,t⟩
  unfold turnTape
  apply congrArg (Sigma.mk (β := Tape) n)
  funext j
  by_cases h : m j.val = true <;> simp [h]

theorem tapeEntry_turnTape (m : ℕ → Bool) (u : BondTape) {k : ℕ} (h : k < u.1) :
    tapeEntry (turnTape m u) k = if m k then turn (tapeEntry u k) else tapeEntry u k := by
  have h' : k < (turnTape m u).1 := h
  rw [tapeEntry,dite_eq_left h',tapeEntry,dite_eq_left h]
  rfl

def applyMask (ω : Network) (m : Address → Bool) : Network :=
  (fun e => turnTape (fun k => m (referenceAt e k)) (ω.1 e),ω.2)

theorem applyMask_twice (ω : Network) (m : Address → Bool) :
    applyMask (applyMask ω m) m = ω :=
  Prod.ext (funext fun e => turnTape_involutive (fun k => m (referenceAt e k)) (ω.1 e)) rfl

theorem measurable_applyMask :
    Measurable fun z : Network × (Address → Bool) => applyMask z.1 z.2 := by
  refine Measurable.prodMk (Measurable.of_eval fun e => ?_) measurable_fst.snd
  have hm : Measurable fun z : BondTape × (Address → Bool) =>
      turnTape (fun k => z.2 (referenceAt e k)) z.1 := by
    refine measurable_from_prod_countable_right fun u => ?_
    let g (v : Fin u.1 → Bool) : BondTape := ⟨u.1,fun i => if v i then turn (u.2 i) else u.2 i⟩
    have hv : Measurable fun m : Address → Bool => fun i : Fin u.1 => m (referenceAt e i.val) :=
      Measurable.of_eval fun i => measurable_pi_apply _
    exact (measurable_of_countable g).comp hv
  have ht : Measurable fun p : Network × (Address → Bool) => (p.1.1 e,p.2) :=
    ((measurable_pi_apply e).comp measurable_fst.fst).prodMk measurable_snd
  exact hm.comp ht

theorem applyMask_shift (a : Site) (ω : Network) (m : Address → Bool) :
    applyMask (shiftNetwork a ω) (m ∘ moveAddress a) = shiftNetwork a (applyMask ω m) := rfl

theorem isAt_iff_orientation (ω : Network) (b : Bool) (p : Address) :
    IsAt ω b p ↔ CopyExists ω p ∧ (copyAt ω p).1 = orientation b p.2.1.2 := by
  rw [IsAt,occupied_iff]
  constructor
  · rintro ⟨h,he⟩
    change p.2.2 < (ω.1 (sideBond p.1 p.2.1)).1 at h
    exact ⟨h,by rw [copyAt,tapeEntry,dite_eq_left h]; exact he⟩
  · rintro ⟨h,he⟩
    change p.2.2 < (ω.1 (sideBond p.1 p.2.1)).1 at h
    rw [copyAt,tapeEntry,dite_eq_left h] at he
    exact ⟨h,he⟩

theorem indexOf_injective {n : Side → ℕ} : Function.Injective (indexOf (n := n)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  change (i,a.val) = (j,b.val) at h
  obtain ⟨hi,ha⟩ := Prod.mk.inj h
  subst j
  rw [Fin.ext ha]

theorem fits_of_pairIndex (s : SiteTape) (w : SitePair) (hl : w.1 = lengths s)
    (h : ∀ b j, Occupied s b j → Occupied s (!b) (pairIndex w j)) : Fits s w := by
  rcases w with ⟨n,p⟩
  change n = lengths s at hl
  subst n
  apply (fits_iff s p).mpr
  intro i
  have he := h (inbound s i) (indexOf i) ⟨i,rfl,rfl⟩
  rw [pairIndex_indexOf] at he
  obtain ⟨j,hj,hb⟩ := he
  have hji : j = p.val i := indexOf_injective hj
  exact hji ▸ hb

variable {ω : Network} {m : Address → Bool} {p : Address} {b : Bool}

theorem IsAt.copyExists (hp : IsAt ω b p) : CopyExists ω p :=
  ((isAt_iff_orientation _ _ _).mp hp).1

theorem IsAt.not_opposite (hp : IsAt ω b p) : ¬IsAt ω (!b) p := by
  intro hq
  have he := ((isAt_iff_orientation _ _ _).mp hp).2.symm.trans
    ((isAt_iff_orientation _ _ _).mp hq).2
  cases b <;> cases hs : p.2.1.2 <;> simp [orientation,hs] at he

theorem copyAt_applyMask (hm : ∀ q, m (cross q) = m q) (hp : CopyExists ω p) :
    copyAt (applyMask ω m) p = if m p then turn (copyAt ω p) else copyAt ω p := by
  have he : m (referenceAt (sideBond p.1 p.2.1) p.2.2) = m p := by
    rw [referenceAt_sideBond]
    split
    · rfl
    · exact hm p
  change tapeEntry (turnTape (fun k => m (referenceAt (sideBond p.1 p.2.1) k))
    (ω.1 (sideBond p.1 p.2.1))) p.2.2 = _
  rw [tapeEntry_turnTape _ _ hp,he]
  rfl

private theorem turn_iff (p : Bool × Bool) (d b v : Bool) :
    (if v then turn p else p).1 = orientation b d ↔
      p.1 = orientation (orientation v b) d := by
  rcases p with ⟨a,c⟩
  cases d <;> cases b <;> cases v <;> cases a <;> cases c <;> decide

theorem isAt_applyMask_iff (hm : ∀ q, m (cross q) = m q) (ω : Network) (b : Bool) (p : Address) :
    IsAt (applyMask ω m) b p ↔ IsAt ω (orientation (m p) b) p := by
  rw [isAt_iff_orientation,isAt_iff_orientation]
  change CopyExists ω p ∧ _ ↔ _
  refine and_congr_right fun hp => ?_
  rw [copyAt_applyMask hm hp]
  exact turn_iff _ _ _ _

theorem valid_applyMask (h : Valid ω) (hm : ∀ q, m (cross q) = m q)
    (hp : ∀ b q, IsAt ω b q → m (pairAddress ω.2 q) = m q) :
    Valid (applyMask ω m) := by
  intro x
  refine fits_of_pairIndex _ _ (h x).length ?_
  intro d j hj
  change IsAt (applyMask ω m) d (x,j) at hj
  change IsAt (applyMask ω m) (!d) (pairAddress ω.2 (x,j))
  rw [isAt_applyMask_iff hm] at hj ⊢
  rw [hp _ _ hj]
  have he : orientation (m (x,j)) (!d) = !(orientation (m (x,j)) d) := by
    cases m (x,j) <;> rfl
  rw [he]
  exact hj.paired h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end

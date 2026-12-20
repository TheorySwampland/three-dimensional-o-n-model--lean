module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelStepPalm
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.Group.Action.End
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Int.Interval

/-! Only actual departures count as orbit addresses. The integer powers
of the successor enumerate a finite cycle or an injectively parametrised
two-sided orbit. Distinct addresses may have the same site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

def SameOrbit (ω : Network) (p q : Address) : Prop :=
  IsAt ω false p ∧ IsAt ω false q ∧ (stepPerm ω).SameCycle p q

def InfiniteOrbit (ω : Network) (p : Address) : Prop :=
  IsAt ω false p ∧ Function.Injective (fun n : ℤ => (stepPerm ω ^ n) p)

def Visits (ω : Network) (p : Address) (x : Site) : Prop :=
  ∃ i, SameOrbit ω p (x,i)

def Connected (ω : Network) (x y : Site) : Prop :=
  ∃ i j, SameOrbit ω (x,i) (y,j)

def SingleInfinite (ω : Network) : Prop :=
  ∃ p, InfiniteOrbit ω p ∧ ∀ q, InfiniteOrbit ω q → SameOrbit ω p q

def UniqueAt (ω : Network) (x : Site) : Prop :=
  SingleInfinite ω ∧ ∃ i, InfiniteOrbit ω (x,i)

def MultipleInfinite (ω : Network) : Prop :=
  ∃ p q, InfiniteOrbit ω p ∧ InfiniteOrbit ω q ∧ ¬SameOrbit ω p q

variable {ω : Network} {p q r : Address} {x y : Site}

theorem SameOrbit.refl (hp : IsAt ω false p) : SameOrbit ω p p :=
  ⟨hp,hp,Equiv.Perm.SameCycle.rfl⟩

theorem SameOrbit.symm (h : SameOrbit ω p q) : SameOrbit ω q p :=
  ⟨h.2.1,h.1,h.2.2.symm⟩

theorem SameOrbit.trans (h : SameOrbit ω p q) (h' : SameOrbit ω q r) : SameOrbit ω p r :=
  ⟨h.1,h'.2.1,h.2.2.trans h'.2.2⟩

theorem SameOrbit.infiniteOrbit (h : SameOrbit ω p q) (hp : InfiniteOrbit ω p) :
    InfiniteOrbit ω q := by
  refine ⟨h.2.1,?_⟩
  obtain ⟨k,rfl⟩ := h.2.2
  intro i j he
  apply hp.2
  apply (stepPerm ω ^ k).injective
  change (stepPerm ω ^ k) ((stepPerm ω ^ i) p) = (stepPerm ω ^ k) ((stepPerm ω ^ j) p)
  rw [Equiv.Perm.zpow_apply_comm _ k i,Equiv.Perm.zpow_apply_comm _ k j]
  exact he

theorem SameOrbit.infiniteOrbit_iff (h : SameOrbit ω p q) :
    InfiniteOrbit ω p ↔ InfiniteOrbit ω q :=
  ⟨h.infiniteOrbit,h.symm.infiniteOrbit⟩

theorem stepPerm_bijOn (h : Valid ω) :
    Set.BijOn (stepPerm ω) {p | IsAt ω false p} {p | IsAt ω false p} :=
  (stepPerm ω).bijOn' (fun _ hp => IsAt.successor hp h)
    (fun _ hp => IsAt.predecessor hp h)

theorem sameOrbit_zpow (h : Valid ω) (hp : IsAt ω false p) (n : ℤ) :
    SameOrbit ω p ((stepPerm ω ^ n) p) :=
  ⟨hp,((stepPerm_bijOn h).perm_zpow n).mapsTo hp,n,rfl⟩

theorem infiniteOrbit_successor (h : Valid ω) (p : Address) :
    InfiniteOrbit ω (successor ω p) ↔ InfiniteOrbit ω p := by
  constructor
  · intro hp
    have h0 := hp.1.predecessor h
    rw [predecessor_successor] at h0
    exact SameOrbit.infiniteOrbit ⟨hp.1,h0,Equiv.Perm.SameCycle.rfl.apply_left⟩ hp
  · intro hp
    exact SameOrbit.infiniteOrbit ⟨hp.1,hp.1.successor h,Equiv.Perm.SameCycle.rfl.apply_right⟩ hp

theorem sameOrbit_eq_range (h : Valid ω) (hp : IsAt ω false p) :
    {q | SameOrbit ω p q} = Set.range (fun n : ℤ => (stepPerm ω ^ n) p) := by
  ext q
  constructor
  · exact fun hq => hq.2.2
  · rintro ⟨n,rfl⟩
    exact sameOrbit_zpow h hp n

private theorem finite_range_of_not_injective (f : Equiv.Perm Address) (p : Address)
    (h : ¬Function.Injective (fun n : ℤ => (f ^ n) p)) :
    (Set.range (fun n : ℤ => (f ^ n) p)).Finite := by
  let d : ℤ := MulAction.period f p
  have hd : d ≠ 0 := by
    intro hz
    apply h
    intro i j he
    change (f ^ i) p = (f ^ j) p at he
    have hs : f ^ (i-j) • p = p := by
      rw [sub_eq_neg_add,zpow_add,mul_smul]
      change (f ^ (-j)) ((f ^ i) p) = p
      rw [he,zpow_neg,Equiv.Perm.inv_eq_iff_eq]
    have hm : d ∣ i-j := MulAction.zpow_smul_eq_iff_period_dvd.mp hs
    rw [hz,zero_dvd_iff] at hm
    exact sub_eq_zero.mp hm
  refine ((Set.finite_Ico 0 |d|).image (fun n : ℤ => (f ^ n) p)).subset ?_
  rintro _ ⟨n,rfl⟩
  exact ⟨n % d,⟨Int.emod_nonneg _ hd,Int.emod_lt_abs _ hd⟩,
    MulAction.zpow_mod_period_smul (g := f) (a := p) n⟩

theorem infiniteOrbit_iff (h : Valid ω) (p : Address) :
    InfiniteOrbit ω p ↔ {q | SameOrbit ω p q}.Infinite := by
  by_cases hp : IsAt ω false p
  · rw [sameOrbit_eq_range h hp]
    constructor
    · exact fun hi => Set.infinite_range_of_injective hi.2
    · intro hi
      refine ⟨hp,?_⟩
      by_cases hn : Function.Injective (fun n : ℤ => (stepPerm ω ^ n) p)
      · exact hn
      · exact (hi (finite_range_of_not_injective _ _ hn)).elim
  · simp [InfiniteOrbit,SameOrbit,hp]

theorem SingleInfinite.sameOrbit (h : SingleInfinite ω) (hp : InfiniteOrbit ω p)
    (hq : InfiniteOrbit ω q) : SameOrbit ω p q := by
  obtain ⟨r,_,hr⟩ := h
  exact (hr p hp).symm.trans (hr q hq)

theorem SingleInfinite.exists_uniqueAt (h : SingleInfinite ω) : ∃ x, UniqueAt ω x := by
  obtain ⟨⟨x,i⟩,hp,hu⟩ := h
  exact ⟨x,⟨(x,i),hp,hu⟩,i,hp⟩

theorem UniqueAt.connected (hx : UniqueAt ω x) (hy : UniqueAt ω y) : Connected ω x y := by
  obtain ⟨h,i,hi⟩ := hx
  obtain ⟨_,j,hj⟩ := hy
  exact ⟨i,j,h.sameOrbit hi hj⟩

theorem SingleInfinite.not_multiple (h : SingleInfinite ω) : ¬MultipleInfinite ω := by
  rintro ⟨p,q,hp,hq,hn⟩
  exact hn (h.sameOrbit hp hq)

theorem InfiniteOrbit.multiple_of_not_single (hp : InfiniteOrbit ω p) (h : ¬SingleInfinite ω) :
    MultipleInfinite ω := by
  have hn : ¬∀ q, InfiniteOrbit ω q → SameOrbit ω p q := fun hh => h ⟨p,hp,hh⟩
  obtain ⟨q,hq⟩ := not_forall.mp hn
  exact ⟨p,q,hp,not_imp.mp hq⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end

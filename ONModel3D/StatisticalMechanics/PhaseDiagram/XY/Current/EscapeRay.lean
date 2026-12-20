module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelStepFlip

/-! A half-edge is followed away from its site, regardless of its original
direction. Among nonreturning halves on a single orbit there can be at most
one of each direction. A periodic orbit cannot supply even one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped Topology ENNReal

variable {ω : Network} {p q : Address} {x : Site} {b : Bool}

/-- Starting at this half-edge, the walk never revisits the initial site. -/
def NoReturn (ω : Network) (p : Address) : Prop :=
  ∀ n : ℕ, 0 < n → ((successor ω)^[n] p).1 ≠ p.1

theorem NoReturn.time_eq_zero (hp : NoReturn ω p) (hq : NoReturn ω q)
    (he : p.1 = q.1) {z : ℤ} (hz : (stepPerm ω ^ z) p = q) : z = 0 := by
  match z with
  | (n : ℕ) =>
    by_cases h : n = 0
    · simp [h]
    rw [zpow_natCast] at hz
    exact (hp n (Nat.pos_of_ne_zero h) ((congrArg Prod.fst hz).trans he.symm)).elim
  | .negSucc n =>
    rw [zpow_negSucc,Equiv.Perm.inv_eq_iff_eq] at hz
    exact (hq (n+1) (Nat.succ_pos _) ((congrArg Prod.fst hz.symm).trans he)).elim

theorem NoReturn.injective_zpow (hp : NoReturn ω p) :
    Function.Injective (fun n : ℤ => (stepPerm ω ^ n) p) := by
  intro i j he
  change (stepPerm ω ^ i) p = (stepPerm ω ^ j) p at he
  apply sub_eq_zero.mp
  apply hp.time_eq_zero hp rfl
  rw [sub_eq_neg_add,zpow_add,Equiv.Perm.mul_apply,he,zpow_neg,Equiv.Perm.inv_eq_iff_eq]

theorem NoReturn.eq_of_sameCycle (hp : NoReturn ω p) (hq : NoReturn ω q)
    (he : p.1 = q.1) (hc : (stepPerm ω).SameCycle p q) : p = q := by
  obtain ⟨z,hz⟩ := hc
  rw [hp.time_eq_zero hq he hz] at hz
  exact hz

/-- The departure of the same copy. For an incoming half it is at the
other endpoint of the bond. -/
def rayDeparture (b : Bool) (p : Address) : Address := if b then cross p else p

theorem NoReturn.infinite (hp : NoReturn ω p) (hb : IsAt ω b p) :
    InfiniteOrbit ω (rayDeparture b p) := by
  cases b
  · exact ⟨hb,hp.injective_zpow⟩
  · exact ⟨hb.crossed,(injective_zpow_cross ω p).mpr hp.injective_zpow⟩

theorem NoReturn.eq_of_sameOrbit (hp : NoReturn ω p) (hq : NoReturn ω q)
    (he : p.1 = q.1)
    (hc : SameOrbit ω (rayDeparture b p) (rayDeparture b q)) : p = q := by
  apply hp.eq_of_sameCycle hq he
  cases b
  · exact hc.2.2
  · exact (sameCycle_cross_iff ω p q).mp hc.2.2

def Nonreturning (ω : Network) (x : Site) (j : Index) : Prop :=
  j.2 < (siteTape x ω.1 j.1).1 ∧ NoReturn ω (x,j)

theorem Nonreturning.exists_direction {j : Index} (h : Nonreturning ω x j) :
    ∃ b, IsAt ω b (x,j) := by
  let i : HalfEdge (lengths (siteTape x ω.1)) := ⟨j.1,⟨j.2,h.1⟩⟩
  exact ⟨inbound (siteTape x ω.1) i,i,rfl,rfl⟩

theorem nonreturning_le_two (hn : ¬ MultipleInfinite ω) {I : Type} [Fintype I]
    (j : I ↪ Index) (hj : ∀ i, Nonreturning ω x (j i)) : Fintype.card I ≤ 2 := by
  choose b hb using fun i => (hj i).exists_direction
  have hi (i) := (hj i).2.infinite (hb i)
  have hinj : Function.Injective b := by
    intro i k h
    have hs : SameOrbit ω (rayDeparture (b i) (x,j i)) (rayDeparture (b k) (x,j k)) := by
      by_contra hs
      exact hn ⟨_,_,hi i,hi k,hs⟩
    rw [h] at hs
    exact j.injective (congrArg Prod.snd ((hj i).2.eq_of_sameOrbit (hj k).2 rfl hs))
  exact (Fintype.card_le_of_injective b hinj).trans_eq Fintype.card_bool

theorem multiple_of_four_nonreturning (j : Fin 4 ↪ Index)
    (hj : ∀ i, Nonreturning ω x (j i)) : MultipleInfinite ω := by
  by_contra hn
  have h := nonreturning_le_two hn j hj
  rw [Fintype.card_fin] at h
  omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end

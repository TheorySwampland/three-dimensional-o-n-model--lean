module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelStepChoice
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelStepFlipMask
import Mathlib.Algebra.Group.Semiconj.Basic

/-! A choice on each infinite orbit of departures reverses the first
directions of its copies. The mark is extended to the arrival half so
it can be read at either endpoint. The unoriented partner maps do not
change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

theorem stepPerm_zpow_cross (ω : Network) (n : ℤ) (p : Address) :
    (stepPerm ω ^ n) (cross p) = cross ((stepPerm ω ^ (-n)) p) := by
  let c := cross_involutive.toPerm cross
  have h : SemiconjBy c (stepPerm ω)⁻¹ (stepPerm ω) := Equiv.ext (cross_predecessor ω)
  rw [zpow_neg,← inv_zpow]
  exact congrArg (fun f : Equiv.Perm Address => f p) (h.zpow_right n).eq.symm

theorem sameCycle_cross_iff (ω : Network) (p q : Address) :
    (stepPerm ω).SameCycle (cross p) (cross q) ↔ (stepPerm ω).SameCycle p q := by
  unfold Equiv.Perm.SameCycle
  refine (Equiv.neg ℤ).exists_congr fun n => ?_
  rw [stepPerm_zpow_cross,cross_involutive.injective.eq_iff]
  rfl

theorem injective_zpow_cross (ω : Network) (p : Address) :
    Function.Injective (fun n : ℤ => (stepPerm ω ^ n) (cross p)) ↔
    Function.Injective (fun n : ℤ => (stepPerm ω ^ n) p) := by
  let f : ℤ → Address := fun n => (stepPerm ω ^ n) p
  simp_rw [stepPerm_zpow_cross]
  exact (cross_involutive.injective.of_comp_iff (f ∘ Equiv.neg ℤ)).trans
    (Function.Injective.of_comp_iff' f (Equiv.neg ℤ).bijective)

/-- Only the departing end can belong to the chosen oriented orbit. -/
def flipMark (ω : Network) (coins : Address → Bool) (p : Address) : Bool :=
  flipChoice ω coins p || flipChoice ω coins (cross p)

theorem flipMark_cross (ω : Network) (coins : Address → Bool) (p : Address) :
    flipMark ω coins (cross p) = flipMark ω coins p := by
  rw [flipMark,cross_involutive p,flipMark,Bool.or_comm]

variable {ω : Network} {p : Address}

theorem flipMark_out (coins : Address → Bool) (hp : IsAt ω false p) :
    flipMark ω coins p = flipChoice ω coins p := by
  have hn : ¬InfiniteOrbit ω (cross p) := fun h => hp.crossed.not_opposite h.1
  rw [flipMark,flipChoice_of_not_infinite coins hn,Bool.or_false]

theorem flipMark_pair_out (coins : Address → Bool) (h : Valid ω) (hp : IsAt ω false p) :
    flipMark ω coins (pairAddress ω.2 p) = flipMark ω coins p := by
  have hp' := hp.predecessor h
  have ho : SameOrbit ω (predecessor ω p) p :=
    ⟨hp',hp,Equiv.Perm.SameCycle.rfl.symm_apply_left⟩
  have he : flipMark ω coins (predecessor ω p) = flipMark ω coins (pairAddress ω.2 p) :=
    flipMark_cross _ _ _
  rw [← he,flipMark_out coins hp',flipMark_out coins hp,flipChoice_sameOrbit coins ho]

theorem flipMark_pair (coins : Address → Bool) (h : Valid ω) (b : Bool) (p : Address)
    (hp : IsAt ω b p) : flipMark ω coins (pairAddress ω.2 p) = flipMark ω coins p := by
  cases b
  · exact flipMark_pair_out coins h hp
  · have he := flipMark_pair_out coins h (hp.paired h)
    rw [pairAddress_involutive ω.2 p] at he
    exact he.symm

theorem measurable_flipMark :
    Measurable fun z : Network × (Address → Bool) => flipMark z.1 z.2 :=
  Measurable.of_eval fun p =>
    (measurable_of_countable (fun q : Bool × Bool => q.1 || q.2)).comp
      ((measurable_flipChoice p).prodMk (measurable_flipChoice (cross p)))

theorem flipMark_shift (a : Site) (ω : Network) (coins : Address → Bool) :
    flipMark (shiftNetwork a ω) (coins ∘ coinPerm a ω) = flipMark ω coins ∘ moveAddress a := by
  funext p
  rw [flipMark,flipChoice_shift,flipChoice_shift,moveAddress_cross a p]
  rfl

def flipNetwork (ω : Network) (coins : Address → Bool) : Network :=
  applyMask ω (flipMark ω coins)

theorem measurable_flipNetwork :
    Measurable fun z : Network × (Address → Bool) => flipNetwork z.1 z.2 :=
  measurable_applyMask.comp (measurable_fst.prodMk measurable_flipMark)

theorem valid_flipNetwork (h : Valid ω) (coins : Address → Bool) : Valid (flipNetwork ω coins) :=
  valid_applyMask h (flipMark_cross _ _) (flipMark_pair coins h)

theorem flipNetwork_shift (a : Site) (ω : Network) (coins : Address → Bool) :
    flipNetwork (shiftNetwork a ω) (coins ∘ coinPerm a ω) =
      shiftNetwork a (flipNetwork ω coins) := by
  rw [flipNetwork,flipMark_shift,applyMask_shift]
  rfl

theorem flipNetwork_length (ω : Network) (coins : Address → Bool) (e : LatticeBond) :
    ((flipNetwork ω coins).1 e).1 = (ω.1 e).1 := rfl

theorem flipNetwork_pairing (ω : Network) (coins : Address → Bool) :
    (flipNetwork ω coins).2 = ω.2 := rfl

theorem flipNetwork_second (ω : Network) (coins : Address → Bool) (e : LatticeBond)
    (j : Fin (ω.1 e).1) : (((flipNetwork ω coins).1 e).2 j).2 = ((ω.1 e).2 j).2 := by
  change (if flipMark ω coins (referenceAt e j.val) then turn ((ω.1 e).2 j)
    else (ω.1 e).2 j).2 = _
  split <;> rfl

theorem copyAt_flipNetwork (coins : Address → Bool) (hp : IsAt ω false p) :
    copyAt (flipNetwork ω coins) p =
      if flipChoice ω coins p then turn (copyAt ω p) else copyAt ω p := by
  rw [flipNetwork,copyAt_applyMask (flipMark_cross ω coins) hp.copyExists,flipMark_out coins hp]

theorem isAt_flipNetwork (coins : Address → Bool) (hp : IsAt ω false p) :
    IsAt (flipNetwork ω coins) false (if flipChoice ω coins p then cross p else p) := by
  rw [flipNetwork,isAt_applyMask_iff (flipMark_cross ω coins)]
  cases he : flipChoice ω coins p with
  | false =>
    rw [ite_eq_right (by decide : ¬false = true),flipMark_out coins hp,he]
    exact hp
  | true =>
    rw [ite_eq_left rfl,flipMark_cross,flipMark_out coins hp,he]
    exact hp.crossed

theorem infiniteOrbit_flipNetwork (coins : Address → Bool) (hp : IsAt ω false p) :
    InfiniteOrbit (flipNetwork ω coins) (if flipChoice ω coins p then cross p else p) ↔
      InfiniteOrbit ω p := by
  refine and_congr ⟨fun _ => hp,fun _ => isAt_flipNetwork coins hp⟩ ?_
  split
  · exact injective_zpow_cross ω p
  · rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end

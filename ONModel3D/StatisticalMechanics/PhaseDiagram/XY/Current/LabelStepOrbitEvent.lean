module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelStepOrbit
import Mathlib.Algebra.Group.Semiconj.Basic

/-! Measurability and translation covariance of orbit events. The
countable ambient addresses allow all integer times and all pairs of
actual departures to be checked simultaneously. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

private theorem measurable_address_iterate {f : Network → Address → Address}
    (hf : ∀ p, Measurable fun ω => f ω p) (p : Address) (n : ℕ) :
    Measurable fun ω => (f ω)^[n] p := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hm : Measurable fun z : Network × Address => f z.1 z.2 :=
      measurable_from_prod_countable_left hf
    simp_rw [Function.iterate_succ_apply']
    exact hm.comp (measurable_id.prodMk ih)

theorem measurable_step_zpow (p : Address) (n : ℤ) :
    Measurable fun ω => (stepPerm ω ^ n) p := by
  match n with
  | (m : ℕ) =>
    simp only [zpow_natCast]
    exact measurable_address_iterate (f := successor) measurable_successor p m
  | .negSucc m =>
    simp only [zpow_negSucc,← inv_pow]
    exact measurable_address_iterate (f := predecessor) measurable_predecessor p (m + 1)

theorem measurableSet_sameOrbit (p q : Address) :
    MeasurableSet {ω | SameOrbit ω p q} := by
  simp only [SameOrbit,Equiv.Perm.SameCycle,Set.ofPred_and,Set.ofPred_exists]
  exact (measurableSet_isAt false p).inter ((measurableSet_isAt false q).inter
    (MeasurableSet.iUnion fun n => (measurable_step_zpow p n) (measurableSet_singleton q)))

theorem measurableSet_infiniteOrbit (p : Address) :
    MeasurableSet {ω | InfiniteOrbit ω p} := by
  have he : {ω | Function.Injective (fun n : ℤ => (stepPerm ω ^ n) p)} =
      {ω | ∀ i j : ℤ, (stepPerm ω ^ i) p = (stepPerm ω ^ j) p → i = j} := by
    ext ω
    change Function.Injective (fun n : ℤ => (stepPerm ω ^ n) p) ↔
      ∀ i j : ℤ, (stepPerm ω ^ i) p = (stepPerm ω ^ j) p → i = j
    exact ⟨fun h i j => @h i j,fun h i j => h i j⟩
  simp only [InfiniteOrbit,Set.ofPred_and,he,Set.ofPred_forall]
  exact (measurableSet_isAt false p).inter (MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun j => (measurableSet_eq_fun (measurable_step_zpow p i)
      (measurable_step_zpow p j)).imp (MeasurableSet.const (i = j)))

theorem measurableSet_visits (p : Address) (x : Site) :
    MeasurableSet {ω | Visits ω p x} := by
  simp only [Visits,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun i => measurableSet_sameOrbit p (x,i)

theorem measurableSet_connected (x y : Site) :
    MeasurableSet {ω | Connected ω x y} := by
  simp only [Connected,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    measurableSet_sameOrbit (x,i) (y,j)

theorem measurableSet_singleInfinite : MeasurableSet {ω | SingleInfinite ω} := by
  simp only [SingleInfinite,Set.ofPred_exists,Set.ofPred_and,Set.ofPred_forall]
  exact MeasurableSet.iUnion fun p => (measurableSet_infiniteOrbit p).inter
    (MeasurableSet.iInter fun q => (measurableSet_infiniteOrbit q).imp (measurableSet_sameOrbit p q))

theorem measurableSet_uniqueAt (x : Site) : MeasurableSet {ω | UniqueAt ω x} := by
  simp only [UniqueAt,Set.ofPred_and,Set.ofPred_exists]
  exact measurableSet_singleInfinite.inter (MeasurableSet.iUnion fun i =>
    measurableSet_infiniteOrbit (x,i))

theorem measurableSet_multipleInfinite : MeasurableSet {ω | MultipleInfinite ω} := by
  simp only [MultipleInfinite,Set.ofPred_exists,Set.ofPred_and]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q =>
    (measurableSet_infiniteOrbit p).inter ((measurableSet_infiniteOrbit q).inter
      (measurableSet_sameOrbit p q).compl)

theorem moveAddress_zpow (a : Site) (ω : Network) (n : ℤ) (p : Address) :
    moveAddress a ((stepPerm (shiftNetwork a ω) ^ n) p) =
      (stepPerm ω ^ n) (moveAddress a p) := by
  have hs : SemiconjBy (moveAddress a) (stepPerm (shiftNetwork a ω)) (stepPerm ω) :=
    Equiv.ext (moveAddress_successor a ω)
  exact congrArg (fun f : Equiv.Perm Address => f p) (hs.zpow_right n).eq

theorem sameOrbit_shift (a : Site) (ω : Network) (p q : Address) :
    SameOrbit (shiftNetwork a ω) p q ↔ SameOrbit ω (moveAddress a p) (moveAddress a q) := by
  refine and_congr (isAt_shift a ω false p) (and_congr (isAt_shift a ω false q) ?_)
  unfold Equiv.Perm.SameCycle
  apply exists_congr
  intro n
  rw [← (moveAddress a).injective.eq_iff,moveAddress_zpow]

theorem infiniteOrbit_shift (a : Site) (ω : Network) (p : Address) :
    InfiniteOrbit (shiftNetwork a ω) p ↔ InfiniteOrbit ω (moveAddress a p) := by
  refine and_congr (isAt_shift a ω false p) ?_
  rw [← (moveAddress a).injective.of_comp_iff]
  simp only [Function.comp_def,moveAddress_zpow]

theorem visits_shift (a : Site) (ω : Network) (p : Address) (x : Site) :
    Visits (shiftNetwork a ω) p x ↔ Visits ω (moveAddress a p) (a+x) :=
  exists_congr fun i => sameOrbit_shift a ω p (x,i)

theorem connected_shift (a : Site) (ω : Network) (x y : Site) :
    Connected (shiftNetwork a ω) x y ↔ Connected ω (a+x) (a+y) :=
  exists_congr fun i => exists_congr fun j => sameOrbit_shift a ω (x,i) (y,j)

theorem singleInfinite_shift (a : Site) (ω : Network) :
    SingleInfinite (shiftNetwork a ω) ↔ SingleInfinite ω := by
  unfold SingleInfinite
  refine (moveAddress a).exists_congr fun p => and_congr (infiniteOrbit_shift a ω p) ?_
  exact (moveAddress a).forall_congr fun q =>
    imp_congr (infiniteOrbit_shift a ω q) (sameOrbit_shift a ω p q)

theorem uniqueAt_shift (a : Site) (ω : Network) (x : Site) :
    UniqueAt (shiftNetwork a ω) x ↔ UniqueAt ω (a+x) :=
  and_congr (singleInfinite_shift a ω) (exists_congr fun i => infiniteOrbit_shift a ω (x,i))

theorem multipleInfinite_shift (a : Site) (ω : Network) :
    MultipleInfinite (shiftNetwork a ω) ↔ MultipleInfinite ω := by
  unfold MultipleInfinite
  exact (moveAddress a).exists_congr fun p => (moveAddress a).exists_congr fun q =>
    and_congr (infiniteOrbit_shift a ω p) (and_congr (infiniteOrbit_shift a ω q)
      (not_congr (sameOrbit_shift a ω p q)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end

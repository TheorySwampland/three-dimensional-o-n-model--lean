module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Front.Pressure
public import UniqueCFT.Entropy.Loop.Anchor.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Buffer.Weak

/-! A bounded history can be read directly in the finite window.
Opposite histories have nonnegative total pressure by weak monotonicity,
without a limit for the complement of a window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Tip.Order

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Anchor

variable {ι : Type*} [LinearOrder ι] {S : Finset Sweep.Site → ℝ} {M : ℝ}
    {A B D K : Set ℂ} {z : ℂ}

theorem weak (he : ExteriorMonotone S) {P Q : Finset Sweep.Site}
    (hp : 0 ∉ P) (hq : 0 ∉ Q) (hd : Disjoint P Q) :
    0 ≤ increment S 0 P + increment S 0 Q := by
  have hs : ({0} : Finset Sweep.Site) ⊆ insert 0 Q :=
    Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..)
  have hu := he {0} P {0} (insert 0 Q) (Finset.Subset.refl _) hs
    (Finset.disjoint_insert_right.mpr ⟨hp,hd⟩)
  rw [Finset.singleton_union,Finset.sdiff_singleton_eq_erase,Finset.erase_insert hq] at hu
  rw [increment,increment]
  linarith only [hu]

theorem reverse (he : ExteriorMonotone S) (hm : SiteBound S M)
    (ha : Sweep.Window A) (hb : Sweep.Window B)
    (hd : ∀ᵐ a ∂orientation, ∀ i : Sweep.Site, i ≠ 0 → z + rotation a (embed i) ∈ A →
      z + rotation a (embed i) ∉ B) :
    0 ≤ Repair.pressure S A z + Repair.pressure S B z := by
  rw [Repair.pressure,Repair.pressure,← integral_add
    (Front.score_integrable hm ha _) (Front.score_integrable hm hb _)]
  apply integral_nonneg_of_ae
  filter_upwards [hd] with a h
  apply weak (P := Repair.environment A a z) (Q := Repair.environment B a z)
    he (Finset.notMem_erase _ _) (Finset.notMem_erase _ _)
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  rw [Repair.mem_env ha] at hi
  exact h i hi.1 hi.2 ((Repair.mem_env hb ..).mp hj).2

variable (o : Anchor.Order ι)

def score (S : Finset Sweep.Site → ℝ) (A B : Set ℂ) (a : Circle) (z : ℂ) :=
  Repair.score S (o.history A B z) a z

theorem measurable (S : Finset Sweep.Site → ℝ) (ha : Sweep.Window A) (hb : Sweep.Window B) :
    Measurable (Function.uncurry (score o S A B)) := by
  apply (measurable_of_countable (increment S 0)).comp
    (f := fun p : Circle × ℂ => Repair.environment (o.history A B p.2) p.1 p.2)
  apply measurable_finset_iff.mpr
  intro i
  have hm : Measurable (fun p : Circle × ℂ => (p.2,p.2 + rotation p.1 (embed i))) :=
    measurable_snd.prodMk (measurable_snd.add
      ((Circle.measurable_coe.comp measurable_fst).mul_const _))
  by_cases hi : i = 0
  · simp only [Repair.mem_env (o.window ha hb _),hi,ne_eq,not_true_eq_false,false_and]
    exact measurable_const
  simp only [Repair.mem_env (o.window ha hb _),ne_eq,hi,not_false_eq_true,true_and]
  exact measurableSet_setOfPred.mp (hm (o.measurable_history ha hb))

theorem added (ht : TranslationInvariant S) (ha : Sweep.Window A)
    (hb : Sweep.Window B) (hd : Disjoint A B) (ω : Circle × ℂ) :
    scoreSum (score o S A B) A ω = S (sites ω (A ∪ B)) - S (sites ω B) := by
  rw [sites_union ha.bounded hb.bounded,Finset.union_comm,sweep_eq _ _ (o.index_inj ω).injOn]
  apply Finset.sum_congr rfl
  intro i hi
  rw [score,← o.sites_history ha hb hd ω i hi,← Repair.shift_env (o.window ha hb _)]
  simpa only [Repair.score,zero_add] using
    (ht.increment_add i 0 (Repair.environment (o.history A B (position ω i))
      ω.1 (position ω i))).symm

theorem integral (ht : TranslationInvariant S) (hm : SiteBound S M)
    (ha : Sweep.Window A) (hb : Sweep.Window B) (hd : Disjoint A B) :
    (∫ z in A, Repair.pressure S (o.history A B z) z) =
      Sweep.average S (A ∪ B) - Sweep.average S B := by
  unfold Sweep.average
  rw [← integral_sub (integrable_sites S (ha.union hb)) (integrable_sites S hb)]
  exact (integral_scoreSum (measurable o S ha hb)
    (fun _ _ => Repair.score_bound hm ..) ha).symm.trans
      (integral_congr_ae (.of_forall (added o ht ha hb hd)))

theorem integrable (hm : SiteBound S M) (ha : Sweep.Window A) (hb : Sweep.Window B) :
    IntegrableOn (fun z => Repair.pressure S (o.history A B z) z) A := by
  have : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.mpr ha.bounded.measure_lt_top.ne
  exact Integrable.of_bound
    (measurable o S ha hb).stronglyMeasurable.integral_prod_left.aestronglyMeasurable M (.of_forall fun _ => by
      rw [Real.norm_eq_abs]; exact Repair.pressure_bound hm ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Tip.Order
end

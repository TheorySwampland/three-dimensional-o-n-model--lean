module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay.Edge

/-! A rejected sample can be tested at the middle clock of the two
arms. Moving a small initial segment past that observation increases
the permitted local time by at most the total stay in its domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay

open MeasureTheory NonGaussian Bridge Bridge.Chain
open scoped ENNReal Classical

variable {I : Type} {Y : Finset I} {Q : (I → ℝ) → Prop} {P : Prop}
    {F : Reading I} {m : ℝ} {q r t : I → ℝ}

def gate (Y : Finset I) (m : ℝ) (P : Prop) (Q : (I → ℝ) → Prop)
    (F : Reading I) (r t : I → ℝ) :=
  if P ∨ Q t ∨ Marked.stay Y r ≤ m ∨ Marked.stay Y t - Marked.stay Y r ≤ m
    then F t else 0

theorem measurable_gate (Y : Finset I) (m : ℝ) (P : Prop)
    (hQ : MeasurableSet {t | Q t}) (hf : Measurable F) :
    Measurable (Function.uncurry (gate Y m P Q F)) := by
  have hr : Measurable fun z : (I → ℝ) × (I → ℝ) => Marked.stay Y z.1 :=
    (measurable_stay Y).comp measurable_fst
  have ht : Measurable fun z : (I → ℝ) × (I → ℝ) => Marked.stay Y z.2 :=
    (measurable_stay Y).comp measurable_snd
  have hp : MeasurableSet {_z : (I → ℝ) × (I → ℝ) | P} :=
    by by_cases h : P <;> simp [h]
  exact Measurable.ite (hp.union ((hQ.preimage measurable_snd).union
    ((measurableSet_le hr measurable_const).union
      (measurableSet_le (ht.sub hr) measurable_const)))) (hf.comp measurable_snd) measurable_const

theorem gate_le (Y : Finset I) (m : ℝ) (P : Prop) (Q : (I → ℝ) → Prop) (F : Reading I)
    (hr : r ≤ 1) (ht : t ≤ r) :
    gate Y m P Q F r t ≤ edge Y m F r t + (if Q t then F t else 0) +
      (if P then F t else 0) := by
  unfold gate
  split
  · rename_i h
    rcases h with h|h|h|h
    · rw [ite_eq_left h]; exact le_add_self
    · rw [ite_eq_left h]; exact le_add_self.trans le_self_add
    · exact (early F hr h).trans (le_self_add.trans le_self_add)
    exact (late F ht h).trans (le_self_add.trans le_self_add)
  exact bot_le

theorem gate_eq (h : ¬ P → Marked.stay Y q = Marked.stay Y r) :
    gate Y m P Q F q = gate Y m P Q F r := by
  by_cases hp : P
  · funext
    simp [gate,hp]
  funext
  simp only [gate,h hp]

variable [Fintype I] {D H : I → Prop} {T : Test I}

structure Screen (D H : I → Prop) (T : Test I) (Q : (I → ℝ) → Prop) (m : ℝ) : Prop where
  nonneg : 0 ≤ m
  measurable : MeasurableSet {t | Q t}
  small : ∀ t, 0 ≤ t → t ≤ 1 → ¬ Q t →
    Marked.stay (Finset.univ.filter D) t ≤ m
  accept : ∀ p r s t, Kept D 1 p → Kept H p r → Kept H r s → 0 ≤ t → t ≤ s →
    ¬ Q t → 3*m ≤ Marked.stay Finset.univ r →
    3*m ≤ Marked.stay Finset.univ s - Marked.stay Finset.univ r → T p r s

private theorem in_domain (hr : Kept D q r) (hq : q ≤ 1) (ht : t ≤ r) (Y : Finset I) :
    Marked.stay Y r - Marked.stay Y q ≤ Marked.stay (Finset.univ.filter D) t := by
  refine (elapsed hr.2.1 (Finset.subset_univ Y)).trans ?_
  unfold Marked.stay
  rw [← Finset.sum_sub_distrib,Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : D i
  · rw [ite_eq_left hi]
    have ha : q i ≤ 1 := hq i
    linarith only [ha,ht i]
  rw [ite_eq_right hi,hr.2.2 i hi,sub_self]

theorem Screen.grow (h : Screen D H T Q m) (Y : Finset I) (P : Prop) (F : Reading I)
    (hq : q ≤ 1) (hr : Kept D q r) (ht : 0 ≤ t) (ht' : t ≤ r) :
    gate Y (3*m) P Q F r t ≤ gate Y (4*m) P Q F q t := by
  have hm := h.nonneg
  unfold gate
  split
  · rename_i he
    refine le_of_eq (ite_eq_left ?_).symm
    rcases he with he|he|he|he
    · exact .inl he
    · exact .inr (.inl he)
    · exact .inr (.inr (.inl ((stay_mono Y hr.2.1).trans (by linarith only [he,hm]))))
    by_cases ho : Q t
    · exact .inr (.inl ho)
    have hb := (in_domain hr hq ht' Y).trans (h.small t ht (ht'.trans (hr.2.1.trans hq)) ho)
    exact .inr (.inr (.inr (by linarith only [he,hb])))
  exact bot_le

theorem Screen.initial (h : Screen D H T Q m) (Y : Finset I) {P : Prop} (F : Reading I)
    {p s : I → ℝ} (hp : Kept D 1 p) (hr : Kept H p r) (hs : Kept H r s)
    (ht : 0 ≤ t) (ht' : t ≤ s) (hh : ¬ P → Marked.stay Y t = Marked.stay Y s)
    (hn : ¬ T p r s) : F t ≤ gate Y (3*m) P Q F r t := by
  unfold gate
  refine le_of_eq (ite_eq_left ?_).symm
  by_contra hbad
  push Not at hbad
  apply hn
  refine h.accept p r s t hp hr hs ht ht' hbad.2.1 ?_ ?_
  · exact hbad.2.2.1.le.trans (stay_subset (hr.2.1.trans hp.2.1) (Finset.subset_univ _))
  rw [hh hbad.1] at hbad
  exact hbad.2.2.2.le.trans (elapsed hs.2.1 (Finset.subset_univ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay
end

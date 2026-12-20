module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.DiagonalFrame

/-! Fibres of the diagonal frequency frame are exchanged by translation
by a fixed point of order two. Summing over both lifts therefore gives
a measurable function of the projected frequency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory

variable (e : Equiv.Perm (Fin 3))

def diagonalOffset : FrequencyTorus := frequencyTriple e halfTurn halfTurn 0

def aliasFrequency (p : FrequencyTorus) : FrequencyTorus := p + diagonalOffset e

theorem aliasFrequency_preserving :
    MeasurePreserving (aliasFrequency e) frequencyHaar frequencyHaar :=
  measurePreserving_add_right _ _

theorem continuous_aliasFrequency : Continuous (aliasFrequency e) :=
  continuous_id.add continuous_const

theorem aliasFrequency_aliasFrequency (p : FrequencyTorus) :
    aliasFrequency e (aliasFrequency e p) = p := by
  unfold aliasFrequency
  have h : diagonalOffset e + diagonalOffset e = 0 := by
    apply frequency_ext e <;> simp [diagonalOffset,halfTurn_add]
  rw [add_assoc,h,add_zero]

theorem diagonalFrequency_offset : diagonalFrequency e (diagonalOffset e) = 0 := by
  refine Prod.ext (funext fun i => ?_) ?_
  · fin_cases i <;> simp [diagonalFrequency_apply,diagonalOffset,halfTurn_add]
  · simp [diagonalFrequency_apply,diagonalOffset]

theorem diagonalFrequency_alias (p : FrequencyTorus) :
    diagonalFrequency e (aliasFrequency e p) = diagonalFrequency e p := by
  rw [aliasFrequency,map_add,diagonalFrequency_offset,add_zero]

theorem diagonalFrequency_kernel {p : FrequencyTorus} (hp : diagonalFrequency e p = 0) :
    p = 0 ∨ p = diagonalOffset e := by
  have ha : p (e 0) + p (e 1) = 0 := congrArg (fun z => z.1 0) hp
  have hb : p (e 2) = 0 := congrArg (fun z => z.1 1) hp
  have hc : p (e 0) = p (e 1) := sub_eq_zero.mp (congrArg Prod.snd hp)
  rw [← hc] at ha
  rcases double_eq_zero ha with h | h
  · exact .inl (frequency_ext e h (hc.symm.trans h) hb)
  · right
    apply frequency_ext e <;> simp [diagonalOffset,← hc,h,hb]

theorem diagonalFrequency_fibre {p q : FrequencyTorus} (hp : diagonalFrequency e p =
    diagonalFrequency e q) : p = q ∨ p = aliasFrequency e q := by
  have h : diagonalFrequency e (p-q) = 0 := by rw [map_sub,hp,sub_self]
  rcases diagonalFrequency_kernel e h with h0 | h1
  · exact .inl (sub_eq_zero.mp h0)
  · right
    rw [aliasFrequency,add_comm,← h1,sub_add_cancel]

def liftSum {A : Type} [AddCommMonoid A] (f : FrequencyTorus → A)
    (z : TransverseTorus × UnitAddCircle) : A :=
  f (diagonalLift e z) + f (aliasFrequency e (diagonalLift e z))

theorem liftSum_apply {A : Type} [AddCommMonoid A] (f : FrequencyTorus → A) (p : FrequencyTorus) :
    liftSum e f (diagonalFrequency e p) = f p + f (aliasFrequency e p) := by
  unfold liftSum
  rcases diagonalFrequency_fibre e (diagonalFrequency_lift e (diagonalFrequency e p)) with h | h
  · rw [h]
  · rw [h,aliasFrequency_aliasFrequency,add_comm]

theorem measurable_liftSum {A : Type} [AddCommMonoid A] [MeasurableSpace A] [MeasurableAdd₂ A]
    {f : FrequencyTorus → A} (hf : Measurable f) : Measurable (liftSum e f) :=
  (hf.comp (measurable_diagonalLift e)).add
    (hf.comp ((aliasFrequency_preserving e).measurable.comp (measurable_diagonalLift e)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end

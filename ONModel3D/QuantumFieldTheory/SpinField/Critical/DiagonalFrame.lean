module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.HalfTurn

/-! The sum, remaining coordinate and difference form the frequency
frame for a diagonal reflection. Its homomorphism is surjective and
sends Haar probability to Haar probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable (e : Equiv.Perm (Fin 3))

def frequencyTriple (a b c : UnitAddCircle) : FrequencyTorus := ![a,b,c] ∘ e.symm

@[simp] theorem frequencyTriple_apply (a b c : UnitAddCircle) (i : Fin 3) :
    frequencyTriple e a b c (e i) = ![a,b,c] i := by simp [frequencyTriple]

theorem frequency_ext {p q : FrequencyTorus} (ha : p (e 0) = q (e 0))
    (hb : p (e 1) = q (e 1)) (hc : p (e 2) = q (e 2)) : p = q := by
  funext i
  obtain ⟨i,rfl⟩ := e.surjective i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

theorem frequencyTriple_offAxes {a b c : UnitAddCircle} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    frequencyTriple e a b c ∈ offAxes := by
  intro i
  obtain ⟨i,rfl⟩ := e.surjective i
  rw [frequencyTriple_apply]
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

def diagonalTransverse : Fin 2 → Site :=
  ![diagonalStep (e 0) (e 1) 1, Pi.single (e 2) 1]

def diagonalNormal : Site := diagonalStep (e 0) (e 1) (-1)

theorem frameReflection_diagonal {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν) :
    FrameReflection ν (diagonalTransverse e) (diagonalNormal e) := by
  apply diagonal_frame hr hs (e 0) (e 1) (e.injective.ne (by decide)) (-1) (.inr rfl)
  intro i
  fin_cases i <;> simp [diagonalTransverse,diagonalStep]

def diagonalFrequency : FrequencyTorus →+ TransverseTorus × UnitAddCircle where
  toFun p := (![p (e 0) + p (e 1),p (e 2)],p (e 0) - p (e 1))
  map_zero' := by
    apply Prod.ext
    · funext i
      fin_cases i <;> simp
    · simp
  map_add' p q := by
    apply Prod.ext
    · funext i
      fin_cases i <;> simp
      abel
    · simp only [Pi.add_apply,Prod.mk_add_mk]
      abel

theorem diagonalFrequency_apply (p : FrequencyTorus) :
    diagonalFrequency e p = (![p (e 0) + p (e 1),p (e 2)],p (e 0) - p (e 1)) := rfl

theorem diagonalFrequency_eq : ⇑(diagonalFrequency e) =
    frequencyFrame (diagonalTransverse e) (diagonalNormal e) := by
  funext p
  refine Prod.ext (funext fun i => ?_) ?_
  · fin_cases i <;>
      simp [diagonalFrequency_apply,frequencyFrame,diagonalTransverse,diagonalStep,along,
        Pi.single_apply,add_smul,ite_smul,Finset.sum_add_distrib]
  · simp [diagonalFrequency_apply,frequencyFrame,diagonalNormal,diagonalStep,along,
      Pi.single_apply,add_smul,ite_smul,Finset.sum_add_distrib,sub_eq_add_neg]

theorem continuous_diagonalFrequency : Continuous (diagonalFrequency e) := by
  rw [diagonalFrequency_eq]
  exact continuous_frequencyFrame _ _

def diagonalLift (z : TransverseTorus × UnitAddCircle) : FrequencyTorus :=
  let t := halfPhase (z.1 0 + z.2)
  frequencyTriple e t (z.1 0 - t) (z.1 1)

theorem measurable_diagonalLift : Measurable (diagonalLift e) := by
  refine Measurable.of_eval fun i => ?_
  obtain ⟨i,rfl⟩ := e.surjective i
  have h := measurable_halfPhase
  fin_cases i <;> simp [diagonalLift] <;> fun_prop

theorem diagonalFrequency_lift (z : TransverseTorus × UnitAddCircle) :
    diagonalFrequency e (diagonalLift e z) = z := by
  rw [diagonalFrequency_apply,diagonalLift]
  dsimp only
  refine Prod.ext (funext fun i => ?_) ?_
  · fin_cases i <;> simp [add_sub_cancel]
  · simp only [frequencyTriple_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [sub_sub_eq_add_sub,halfPhase_add,add_sub_cancel_left]

theorem diagonalFrequency_preserving :
    MeasurePreserving (diagonalFrequency e) frequencyHaar frameHaar := by
  let : frameHaar.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  exact AddMonoidHom.measurePreserving (continuous_diagonalFrequency e)
    (fun z => ⟨diagonalLift e z,diagonalFrequency_lift e z⟩) (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end

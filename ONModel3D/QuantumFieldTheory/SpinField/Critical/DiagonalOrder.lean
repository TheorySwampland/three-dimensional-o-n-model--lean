module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.AngularShift

/-! Extend the monotonicity of the diagonal slice to every strictly
ordered pair at which both lifts are off the coordinate planes. The
starting difference may vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable (e : Equiv.Perm (Fin 3)) {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ρ : ProbabilityMeasure FrequencyTorus} {F : FrequencyTorus → ℝ}

def normalAngle (p : FrequencyTorus) := angleNorm (p (e 0) - p (e 1))

theorem continuous_normalAngle : Continuous (normalAngle e) :=
  continuous_angleNorm.comp ((continuous_apply _).sub (continuous_apply _))

def liftedSum (F : FrequencyTorus → ℝ) (p : FrequencyTorus) := F p + F (aliasFrequency e p)

theorem RegularSpectrum.continuousAt_liftedSum (h : RegularSpectrum ρ F)
    {p : FrequencyTorus} (hp : p ∈ offAxes) (hp' : aliasFrequency e p ∈ offAxes) :
    ContinuousAt (liftedSum e F) p :=
  (h.continuousAt hp).add ((h.continuousAt hp').comp (continuous_aliasFrequency e).continuousAt)

theorem RegularSpectrum.diagonal_ae (h : RegularSpectrum ρ F) (hρ : RepresentsSpinCorrelation ν ρ)
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν) :
    ∀ᵐ z ∂frequencyHaar.prod phaseHaar, normalAngle e z.1 < normalAngle e (diagonalSlide e z) →
      liftedSum e F (diagonalSlide e z) ≤ liftedSum e F z.1 := by
  have ht := (frameReflection_diagonal e hr hs).normal_shift hρ hr hs
  have hm := (diagonalFrequency_preserving e).prod (MeasurePreserving.id phaseHaar)
  have hd := h.diagonal_density e (hρ.absolutelyContinuous hr hs)
  filter_upwards [hm.quasiMeasurePreserving.tendsto_ae.eventually ht,
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hd,
    (diagonalSlide_preserving e).quasiMeasurePreserving.tendsto_ae.eventually hd]
    with z hz h1 h2 hlt
  unfold liftedSum
  rw [h1,h2,diagonalFrequency_slide]
  change angleNorm (diagonalFrequency e z.1).2 <
    angleNorm (diagonalFrequency e (diagonalSlide e z)).2 at hlt
  rw [diagonalFrequency_slide] at hlt
  exact mul_le_mul_of_nonneg_left (hz hlt) (by norm_num)

theorem exists_diagonalSlide {p q : FrequencyTorus}
    (h1 : p (e 0) + p (e 1) = q (e 0) + q (e 1)) (h2 : p (e 2) = q (e 2)) :
    ∃ t, diagonalSlide e (p,t) = q := by
  refine ⟨q (e 0) - p (e 0),frequency_ext e ?_ ?_ ?_⟩
  · simp [diagonalSlide]
  · simp only [diagonalSlide,Pi.add_apply,frequencyTriple_apply,Matrix.cons_val_one]
    calc
      _ = p (e 0) + p (e 1) - q (e 0) := by abel
      _ = _ := by rw [h1,add_sub_cancel_left]
  · simp [diagonalSlide,h2]

theorem RegularSpectrum.diagonal_order (h : RegularSpectrum ρ F)
    (hρ : RepresentsSpinCorrelation ν ρ) (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) {p q : FrequencyTorus} (hp : p ∈ offAxes)
    (hp' : aliasFrequency e p ∈ offAxes) (hq : q ∈ offAxes) (hq' : aliasFrequency e q ∈ offAxes)
    (h1 : p (e 0) + p (e 1) = q (e 0) + q (e 1)) (h2 : p (e 2) = q (e 2))
    (hlt : normalAngle e p < normalAngle e q) :
    liftedSum e F q ≤ liftedSum e F p := by
  obtain ⟨t,rfl⟩ := exists_diagonalSlide e h1 h2
  have hl : ContinuousAt (fun z => liftedSum e F (diagonalSlide e z)) (p,t) :=
    (h.continuousAt_liftedSum e hq hq').comp (continuous_diagonalSlide e).continuousAt
  have hu : ContinuousAt (fun z : FrequencyTorus × UnitAddCircle => liftedSum e F z.1) (p,t) :=
    ContinuousAt.comp (g := liftedSum e F) (f := Prod.fst) (x := (p,t))
      (h.continuousAt_liftedSum e hp hp') continuous_fst.continuousAt
  exact le_of_ae_at hl hu
    (((continuous_normalAngle e).comp continuous_fst).continuousAt.eventually_lt
      ((continuous_normalAngle e).comp (continuous_diagonalSlide e)).continuousAt hlt)
    (h.diagonal_ae e hρ hr hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PhaseLaw

/-! Project the three one-coordinate absolute continuity estimates in
turn. The transverse marginal need not be smooth at the outset. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

abbrev phaseHaar : Measure UnitAddCircle := AddCircle.haarAddCircle

def axisTransverse (i : Fin 3) (j : Fin 2) : Site := Pi.single (i.succAbove j) 1

def removeAxis (i : Fin 3) (p : FrequencyTorus) : TransverseTorus :=
  fun j => p (i.succAbove j)

theorem measurable_removeAxis (i : Fin 3) : Measurable (removeAxis i) :=
  Measurable.of_eval fun j => measurable_pi_apply (i.succAbove j)

theorem along_single (i : Fin 3) (p : FrequencyTorus) : along (Pi.single i 1) p = p i := by
  simp [along,Pi.single_apply,ite_smul]

theorem frequencyFrame_axis (i : Fin 3) :
    frequencyFrame (axisTransverse i) (Pi.single i 1) =
      fun p => (removeAxis i p,p i) := by
  funext p
  simp only [frequencyFrame,axisTransverse,along_single]
  rfl

theorem frameReflection_axis {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν) (i : Fin 3) :
    FrameReflection ν (axisTransverse i) (Pi.single i 1) := by
  apply axis_frame hr hs
  intro j
  exact Pi.single_eq_of_ne (Ne.symm (Fin.succAbove_ne i j)) _

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ρ : ProbabilityMeasure FrequencyTorus}

theorem RepresentsSpinCorrelation.axis_ac (hρ : RepresentsSpinCorrelation ν ρ)
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν) (i : Fin 3) :
    ρ.toMeasure.map (fun p => (p i, removeAxis i p)) ≪
      phaseHaar.prod (ρ.toMeasure.map (removeAxis i)) := by
  have h := (frameReflection_axis hr hs i).absolutelyContinuous hρ hr hs
  simp only [frameLaw,ProbabilityMeasure.toMeasure_map,frequencyFrame_axis] at h
  have hmap := h.map measurable_swap
  have hm := (measurable_removeAxis i).prodMk (measurable_pi_apply i)
  rw [Measure.map_map measurable_swap hm,Measure.prod_swap,Measure.fst,
    Measure.map_map measurable_fst hm] at hmap
  exact hmap

private theorem ac_of_equiv {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} (e : X ≃ᵐ Y) (h : μ.map e ≪ ν.map e) : μ ≪ ν := by
  have he := h.map e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable,
    show e.symm ∘ e = id from funext e.symm_apply_apply,Measure.map_id,Measure.map_id] at he

/-- Absolute continuity on the full frequency torus. The successive
marginals are the last coordinate, the last two and then all three. -/
theorem RepresentsSpinCorrelation.absolutelyContinuous (hρ : RepresentsSpinCorrelation ν ρ)
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν) :
    ρ.toMeasure ≪ torusHaar (Fin 3) := by
  have ha := hρ.axis_ac hr hs
  have h2 : ρ.toMeasure.map (fun p => p 2) ≪ phaseHaar := by
    have h := (ha 2).map measurable_fst
    rw [Measure.map_map measurable_fst ((measurable_pi_apply _).prodMk (measurable_removeAxis _)),
      Measure.map_fst_prod] at h
    exact h.trans ((Measure.AbsolutelyContinuous.refl _).smul_left _)
  have h12 : ρ.toMeasure.map (removeAxis 0) ≪ torusHaar (Fin 2) := by
    let e := MeasurableEquiv.piFinTwo (fun _ => UnitAddCircle)
    apply ac_of_equiv e
    rw [Measure.map_map e.measurable (measurable_removeAxis _),
      (measurePreserving_piFinTwo (fun _ => phaseHaar)).map_eq]
    let f : TransverseTorus → UnitAddCircle := fun q => q 1
    have hf : Measurable f := measurable_pi_apply 1
    have h := (ha 1).map (measurable_id.prodMap hf)
    rw [Measure.map_map (measurable_id.prodMap hf)
      ((measurable_pi_apply _).prodMk (measurable_removeAxis _)),
      ← Measure.map_prod_map _ _ measurable_id hf,Measure.map_id,
      Measure.map_map hf (measurable_removeAxis _)] at h
    exact h.trans ((Measure.AbsolutelyContinuous.refl phaseHaar).prod h2)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 0
  apply ac_of_equiv e
  rw [(measurePreserving_piFinSuccAbove (fun _ => phaseHaar) 0).map_eq]
  exact (ha 0).trans ((Measure.AbsolutelyContinuous.refl phaseHaar).prod h12)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end

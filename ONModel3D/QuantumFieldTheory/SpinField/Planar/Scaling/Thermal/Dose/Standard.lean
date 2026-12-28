module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Fourth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard

/-! The one-charge transport comes from the same cylinder bound as the
relative critical growth. Only the singlet prediction uses the physical
image of the two critical packets. All conclusions refer to the original
field calibration. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Fourth

open Critical NonGaussian Filter MeasureTheory
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {hS : IsRawField S}

theorem Physical.transport (h : Physical ν S f)
    (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
    (hr : Bond.Recovers ν hS f) (ht : Current.BoundedTwist) :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧ Transport.Flow ν k C := by
  obtain ⟨L,hL,_,_,hK,hM,hp⟩ := Length.Remote.peaks ht
  exact h.flow hν hf hr ht hp hK.le hM (by omega)

theorem Physical.prediction (h : Physical ν S f)
    (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
    (hr : Bond.Recovers ν hS f) (ht : Current.BoundedTwist) (M K : ℕ) (hK : 1 ≤ K) :
    ∃ k > 0, ∃ H ≥ (0 : ℝ), ∀ᶠ R in atTop,
      Prediction.Local ν (Unit.T ν) M R K k (11/4) H := by
  obtain ⟨_,_,hC,hflow⟩ := h.transport hν hf hr ht
  exact hr.local_prediction hν hf ht hC hflow M K hK

theorem Physical.heated (h : Physical ν S f)
    (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
    (hr : Bond.Recovers ν hS f) (ht : Current.BoundedTwist)
    {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2} (hq : 0 ≤ q)
    (hrow : HeatedLimit ν S f (Unit.T ν) q u Q P) :
    IsNondegenerate P ∧ P.toMeasure ≠ Measure.dirac (0 : Field 2) ∧
      (∀ r > (0 : ℝ), 0 < Reheat.profile P r ∧
        Tendsto (fun i => Reheat.value ν S f (Unit.T ν) q (u i) (hrow.pos i) r)
          atTop (𝓝 (Reheat.profile P r))) ∧
      ∃ D : ℝ, ∀ᶠ i in atTop, ∀ t ∈ Set.Icc 0 q, rate betaChi (Unit.T ν) m (u i) t < D := by
  obtain ⟨L,hL,_,_,hK,hM,hp⟩ := Length.Remote.peaks ht
  exact h.actual hν hf hr ht hp hK.le hM (by omega) hq hrow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Fourth

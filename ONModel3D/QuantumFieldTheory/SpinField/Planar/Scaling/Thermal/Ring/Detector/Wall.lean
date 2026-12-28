module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Detector.Reset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Detector.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Comparison

/-! Low-charge trials using only critical source readings. No wall,
detector, pairing normalization or family of heated tests has to be
chosen in addition to the original marked spin experiment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion

open Critical Filter MeasureTheory NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {hS : IsRawField S} {f : RealTest} {ι : Type} {l : Filter ι}
    {u : ℕ → ℕ} {j : ι → ℕ} {P : ι → Wall.Pair} {k : ℕ} {A C d : ℝ}

theorem Marks.wall [l.NeBot] (h : Marks l (u ∘ j) P d A)
    (hb : Bond.Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
    (ht : Current.BoundedTwist) (hC : 0 < C) (hflow : Dose.Transport.Flow ν k C)
    (hu : Tendsto u atTop atTop) (hj : Tendsto j l atTop) (hd : d ≤ 3) :
    WallTest (Unit.T ν) u d := by
  have hn := hu.comp hj
  obtain ⟨B,K,Q,hB,hK,hq,hg,hfour⟩ := h.choose ht hd hn
  have hc := Delete.Source.cover_of_bound ht hn hg (hq.bounds.bound hB hK)
  refine ⟨B,K,hB,hK,?_⟩
  intro v hs hv
  have hr (e : Bool) : ColourBounds l B K (u ∘ j) Q e :=
    ⟨hfour v hs hv e, Detection.comparison ht hg (hq.bounds.reset hn hB hK e)⟩
  obtain ⟨m,hm⟩ := (hq.separated hB hK).readings hb hν hf ht hC hflow
    hn hs hv hg hc hq.mean hr
  exact ⟨ι,l,j,Q,m,inferInstance,hj,hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion

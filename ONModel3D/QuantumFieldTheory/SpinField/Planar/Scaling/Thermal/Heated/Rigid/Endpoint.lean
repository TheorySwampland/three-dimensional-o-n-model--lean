module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Input
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The surface law supplies the conformal endpoints independently of
the relative estimate. Keep those endpoints available when choosing the
observation radius of a large reading. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Reheat
open scoped Topology

def EndpointEstimate (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) : Prop :=
  ∀ (u : ℕ → ℕ) (Q P : FieldLaw 2) (_h : HeatedLimit ν S p (Unit.T ν) 1 u Q P),
    Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0) →
    ∀ η, Orbit P (profile P) η → ∀ c C, Growth η c C → 0 < c → 0 < C →
    (∀ Y ∈ Infrared.cluster P (profile P),
      Scales Y (axisDimension Y) ∧ Conformal (componentKernel Y) (axisDimension Y)) → ¬ Large P

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {hS : IsRawField S}

theorem input_of_endpoint (b : Insertion.Base ν S hS p) (hs : SurfaceLaw S)
    (he : EndpointEstimate ν S p) : Uniqueness.ThermalInput ν S p hS := by
  have ht := Current.bounded_twist
  have hf := Eventually.of_forall (f := atTop) (forests b)
  obtain ⟨l,hl,J,M,hJ,hM,hw⟩ := Length.Remote.peaks ht
  obtain ⟨hi,hm,hn,η,C,hη,hη',hC,hg⟩ :=
    Length.data_of_prefix ht (hw.ends (by omega)) hJ.le hM (hw.sources 1) hl
  have hC' := zero_lt_one.trans_le hC
  have hc := inv_pos.mpr hC'
  have hT := b.recovers.tendsto_T b.free b.nonzero
  have hx : Unit.OnClusters ν S p (Set.Iio (11/4)) := by
    intro u hu Q hu' hl
    obtain ⟨d,hd,hs⟩ := b.recovers.onClusters b.free b.nonzero u hu Q hu' hl
    exact ⟨d,hd.2,hs⟩
  refine ⟨b.recovers,ht,hf,hi,hm,hn,?_⟩
  intro u Q P h hz _ _ _
  obtain ⟨_,ho⟩ := actual b.free hS b.nonzero hx ht hf zero_le_one h hz hg.growth hη hc hC'
  have hl := axis_limit b.free hS b.nonzero h hT zero_le_one
  have hsub := ho.cluster_subset hS h hT zero_le_one hz hl hg.growth hc
  have hend := axis_of_surface ht hS hs hg.growth hc hC' ho hsub
  exact (he u Q P h hz η ho _ _ hg.growth hc hC' hend
    (large_of_endpoint b.free hS b.nonzero h hT hz ho hg.growth hc hC' hend)).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

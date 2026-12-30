module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Input
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The tensor experiment and a relative estimate for just two dipoles
suffice for the thermal input to magnetic selection. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

open Critical Filter MeasureTheory NonGaussian Reheat
open scoped Topology

/-- On a heated orbit of vanishing mass the normalized point readings
eventually satisfy the upper power for every sufficiently large inner radius. -/
def RelativeEstimate (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) : Prop :=
  ∀ (u : ℕ → ℕ) (Q P : FieldLaw 2) (_h : HeatedLimit ν S p (Unit.T ν) 1 u Q P),
    Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0) →
    ∀ η, Orbit P (profile P) η → ¬ Large P

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {hS : IsRawField S}

theorem forests (b : Insertion.Base ν S hS p) : ∀ N, Dose.Forest ν (Unit.T ν) N := by
  have ht := Current.bounded_twist
  obtain ⟨_,_,hU,hu⟩ := b.flow
  obtain ⟨_,hv,hv'⟩ := Stress.Fixed.Construction.WallGate.cost_inner ht
  have hs := b.recovers.onClusters b.free b.nonzero
  intro N
  obtain ⟨_,hk,_,hH,hl⟩ := b.recovers.local_prediction b.free b.nonzero ht hU hu N 12 (by decide)
  exact Dose.Prediction.forest b.free hS b.nonzero hs (fun _ he => he.2) hv
    (eventually_atTop.mpr ⟨2,hv'⟩) (Dose.Induction.twelve b.free hS b.nonzero hs
      (fun _ he => he.2) hv (eventually_atTop.mpr ⟨2,hv'⟩) hk hH hl)

theorem input_of_estimate (b : Insertion.Base ν S hS p) (hd : Tensors ν S p)
    (he : RelativeEstimate ν S p) : Uniqueness.ThermalInput ν S p hS := by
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
  intro u Q P h hz hn' _ _
  obtain ⟨_,ho⟩ := actual b.free hS b.nonzero hx ht hf zero_le_one h hz hg.growth hη hc hC'
  have hl := axis_limit b.free hS b.nonzero h hT zero_le_one
  have hs := ho.cluster_subset hS h hT zero_le_one hz hl hg.growth hc
  obtain ⟨_,_,d⟩ := hd u Q P h hz hn' η C hη hη' hC hg ho hs
  exact (he u Q P h hz η ho (large_of_endpoint b.free hS b.nonzero h hT hz ho hg.growth
    hc hC' fun _ hY => d.endpoint hS hg.growth hc hC' ho hs hY)).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Compact

/-! The normalized window on the space of cluster laws. Joint
continuity in scale and law uses continuity of a single initial
mass together with the already established action law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Collision Filter MeasureTheory NonGaussian Set Orbit
open Selection.Speed (spacing)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}
    {ρ : Measure ℝ} {w : ℝ → ℝ}

def initialMass (w : ℝ → ℝ) (μ : FieldLaw 2) :=
  total 0 (profile (axialSpectrum μ) w) 0

theorem continuous_logFactor (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) :
    Continuous (fun q : clusterLaws ν S p × ℝ => logFactor p q.2 q.1.val) := by
  have ht : Continuous spacing := (Real.continuous_exp.comp continuous_neg).subtype_mk _
  have hv : Continuous (fun q : clusterLaws ν S p × ℝ => (spacing q.2, q.1.val)) :=
    (ht.comp continuous_snd).prodMk (continuous_subtypeVal.comp continuous_fst)
  have hg := (continuousOn_gain_joint hν hS hp).comp_continuous hv
    (fun q => ⟨mem_univ _, q.1.property⟩)
  exact (continuous_const.mul continuous_snd).add ((hg.pow 2).log
    (fun q => pow_ne_zero _ (gain_pos hp (cluster_unit hν hS hp q.1.property).1 _).ne'))

theorem continuous_potential (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0)
    (hs : ∀ P ∈ clusterLaws ν S p, Spectrum (axialSpectrum P) w)
    (hd : ∀ P ∈ clusterLaws ν S p, Density (profile (axialSpectrum P) w))
    (hc : ContinuousOn (initialMass w) (clusterLaws ν S p)) :
    Continuous (fun q : clusterLaws ν S p × ℝ =>
      potential 0 (profile (axialSpectrum q.1.val) w) q.2) := by
  have hv : Continuous (fun q : clusterLaws ν S p × ℝ => (q.2, q.1.val)) :=
    continuous_snd.prodMk (continuous_subtypeVal.comp continuous_fst)
  have ht := (continuousOn_timeAct_joint hν hS hp).comp_continuous hv
    (fun q => ⟨mem_univ _, q.1.property⟩)
  have hh := (hc.comp_continuous ht
    (fun q => timeAct_mem hν hS hp q.1.property q.2)).log
      (fun q => ((hd _ (timeAct_mem hν hS hp q.1.property q.2)).total_pos le_rfl 0).ne')
  refine ((continuous_logFactor hν hS hp).add hh).congr fun q => ?_
  simpa only [zero_add] using! (potential_timeAct hν hS hp q.1.property
    (hs _ q.1.property) (hd _ q.1.property) q.2 0).symm

theorem continuousOn_axialReading (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hm : Moment ρ)
    (hs : ∀ P ∈ clusterLaws ν S p, Spectrum (axialSpectrum P) w)
    (hd : ∀ P ∈ clusterLaws ν S p, Density (profile (axialSpectrum P) w))
    (hc : ContinuousOn (initialMass w) (clusterLaws ν S p)) :
    ContinuousOn (axialReading ρ w) (clusterLaws ν S p) := by
  have := clusterLaws_metrizable hν hS hp
  exact continuous_reading (F := fun P => potential 0 (profile (axialSpectrum P) w))
    hm (fun P hP => (hd P hP).regular le_rfl)
    (continuous_potential hν hS hp hs hd hc) 0

theorem axialReading_mem (hm : Moment ρ) (hd : Density (profile (axialSpectrum μ) w)) :
    axialReading ρ w μ ∈ Icc (0 : ℝ) 2 :=
  (hd.regular le_rfl).reading_mem hm 0

variable [SFinite ρ]

theorem axialReading_le (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hm : Moment ρ)
    (hs : Spectrum (axialSpectrum μ) w) (hd : Density (profile (axialSpectrum μ) w))
    (ha : Comparison ρ (axialSpectrum μ) w) {r : ℝ} (hr : 0 ≤ r) :
    axialReading ρ w μ ≤ axialReading ρ w (timeAct p r μ) := by
  rw [axialReading_timeAct hν hS hp hμ hs hd]
  exact ha.monotone hm hs hd le_rfl hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end

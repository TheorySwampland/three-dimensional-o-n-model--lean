module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Round
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Fixed

/-! A positive source confined to a ball with finite physical radius.
Both its pressure and its response use the normalized cluster law.
At any fixed positive curvature, its measured response converges
to the uncut spherical derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical Critical.Interaction MeasureTheory Filter Real Set
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open NonGaussian (betaChi)
open scoped Topology

def field (q : RealTest) (ω : Field 2) : ℝ := ω (componentTest 0 q)

def partition (Q : FieldLaw 2) (q : RealTest) : ℝ :=
  ∫ ω, exp (field q ω) ∂Q.toMeasure

def mean (Q : FieldLaw 2) (q f : RealTest) : ℝ :=
  (∫ ω, field f ω * exp (field q ω) ∂Q.toMeasure) / partition Q q

variable {μ : FieldLaw 2} {c Δ s r : ℝ}

def measured (Q : FieldLaw 2) (Δ : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (hr : 0 < r) : ℝ :=
  mean Q (roundTest Δ hs.1 hr) (flatTest Δ hs) / flatMass s

theorem continuous_field (q : RealTest) : Continuous (field q) := continuous_eval_const _

theorem partition_map (μ : FieldLaw 2) (c : ℝ) (q : RealTest) :
    partition (μ.map fun ω => c • ω) q =
      ∫ ω, exp ((c • ω) (componentTest 0 q)) ∂μ.toMeasure := by
  rw [partition, ProbabilityMeasure.toMeasure_map]
  exact integral_map (scale_law μ c).measurable.aemeasurable
    (continuous_field q).rexp.aestronglyMeasurable

theorem mean_map (μ : FieldLaw 2) (c : ℝ) (q f : RealTest) :
    mean (μ.map fun ω => c • ω) q f =
      (∫ ω, (c • ω) (componentTest 0 f) * exp ((c • ω) (componentTest 0 q)) ∂μ.toMeasure) /
        partition (μ.map fun ω => c • ω) q := by
  rw [mean, ProbabilityMeasure.toMeasure_map]
  exact congrArg (· / _) (integral_map (scale_law μ c).measurable.aemeasurable
    ((continuous_field f).mul (continuous_field q).rexp).aestronglyMeasurable)

variable (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
    (hm : FirstZero.RegularLaw (μ.map fun x => c • x))
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (h : Scales μ Δ)
    (hz : MeasurePreserving zeroMirror μ.toMeasure μ.toMeasure)

include hm hΔ h hz

theorem partition_limit (hs : 0 < s) {R : ℕ → ℝ} (hR : ∀ n, 0 < R n)
    (hr : Tendsto R atTop atTop) :
    Tendsto (fun n => partition (μ.map fun ω => c • ω) (roundTest Δ hs.le (hR n)))
      atTop (𝓝 (exp (free hu (size Δ s)))) := by
  simp_rw [partition_map]
  have hl := round_integral hu hΔ h hz hm hs hR hr (memLp_const (1:ℝ))
  simpa only [one_mul, background_partition hu hm hΔ h hz hs] using hl

theorem measured_limit (hs : s ∈ Ioc (0:ℝ) 1) {R : ℕ → ℝ} (hR : ∀ n, 0 < R n)
    (hr : Tendsto R atTop atTop) :
    Tendsto (fun n => measured (μ.map fun ω => c • ω) Δ ⟨hs.1.le,hs.2⟩ (hR n))
      atTop (𝓝 (response hu hs)) := by
  simp_rw [measured,mean_map,response,background_partition hu hm hΔ h hz hs.1]
  have hn := round_integral hu hΔ h hz hm hs.1 hR hr
    (valued_mem hu (flatTest Δ ⟨hs.1.le,hs.2⟩))
  exact (hn.div (partition_limit hu hm hΔ h hz hs.1 hR hr) (exp_pos _).ne').div_const _

omit hm hΔ hz in
theorem curvature_limit {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hc : Conformal (Magnetic.kernel μ) Δ)
    (hs : s ∈ Ioc (0:ℝ) 1) {R : ℕ → ℝ} (hR : ∀ n, 0 < R n)
    (hr : Tendsto R atTop atTop) :
    Tendsto (fun n => (3-Δ) * measured (Rigid.normalizedLaw μ) Δ ⟨hs.1.le,hs.2⟩ (hR n))
      atTop (𝓝 (profile (freeEnergy hν hS hp hμ h) (3-Δ) s)) := by
  rw [profile_fixed hν hS hp hμ h hc hs]
  have ha := calibrate hν hS hp hμ h
  obtain ⟨_,_,hl⟩ := hμ
  exact (measured_limit ha.2.1 ha.2.2 ha.1 h (Recovery.Plane.mirror_preserving hν hS hl)
    hs hR hr).const_mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
end

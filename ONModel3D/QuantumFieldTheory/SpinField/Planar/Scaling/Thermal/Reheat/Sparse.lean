module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Countable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Final
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Patch

/-! A countable comparison on an unbounded set of orders is equivalent
to conformality at the scaling endpoints. The open patch need not be
stable under inversion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}
  {η c C : ℝ}

theorem sampleTests_iff_conformal (hS : IsRawField S)
    (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos (profile P)) (ho : Orbit P (profile P) η)
    (hg : Growth η c C) (hc : 0 < c) :
    SampleTests T q u h.pos P ↔
      ∀ Y ∈ Infrared.cluster P (profile P), ∀ Δ, Scales Y Δ → Conformal (componentKernel Y) Δ := by
  refine ⟨?_, fun hf => (RatioTests.of_conformal hS h hT hq hz hl ho hg hc hf).sample⟩
  intro hi Y hY Δ hΔ
  obtain ⟨V, hopen, hn, h₀, he⟩ := hi.sparse hS h hT hq hz hl ho hg hc hY hΔ
  obtain ⟨_, _, hlim⟩ := ho.realize hY
  have hp : 0 < Δ := lt_trans (by norm_num : (0:ℝ) < 1/2) (ho.dimension hlim hΔ).1
  obtain ⟨_, _, _, hr⟩ := ho.cluster_subset hS h hT hq hz hl hg hc hY
  exact hr.conformal_of_sparse_patch hS hΔ hp hopen hn h₀ he

theorem sampleTests_iff_ratios (hS : IsRawField S)
    (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos (profile P)) (ho : Orbit P (profile P) η)
    (hg : Growth η c C) (hc : 0 < c) :
    SampleTests T q u h.pos P ↔ RatioTests T q u h.pos P :=
  ⟨fun h' => RatioTests.of_conformal hS h hT hq hz hl ho hg hc
    ((sampleTests_iff_conformal hS h hT hq hz hl ho hg hc).mp h'), RatioTests.sample⟩

variable {e : FieldLaw 2 → ℝ → ℝ} {Z A D : FieldLaw 2 → ℝ}
  {B K H E r J M : ℝ} {L : ℕ}

theorem Input.of_samples (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hs : Unit.OnClusters ν S p (Set.Iio (11 / 4)))
    (hB : Current.BoundedTwist)
    (hf : ∀ᶠ N in atTop, ∃ k > 0, ∃ F ≥ (0 : ℝ), ∀ᶠ n in atTop,
      Dose.Prediction.Local ν (Unit.T ν) N n 12 k (11 / 4) F)
    (hw : Length.Remote.Peaks J M L) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hL : 4 ≤ L)
    (hplane : Plane S e Z B K H E) (ha : AxisReading S (quotient e) Z D A r)
    (ht : AngularTests S (secant (quotient e) Z))
    (hd : ∀ (u : ℕ → ℕ) (Q P : FieldLaw 2) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P),
      Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0) →
      IsNondegenerate P → ∀ η C : ℝ, 0 < η → η ≤ 1/4 → 1 ≤ C →
        Length.Return.Powers 1 η C → ∀ ho : Orbit P (profile P) η,
          SampleTests (Unit.T ν) 1 u h.pos P ∧ ResolutionTests S (h.lattice hS) P η ∧
          ∃ d > (0 : ℝ), 3/2 - η ≤ 2*d ∧
            Heat.DipoleTests h hν hS hp (Unit.tendsto_T hν hS hp hs) zero_lt_one
              ho.strict.relative d) :
    Input ν S p hS := by
  refine of_ratios hν hS hp hs hB hf (hw.ends (by omega)) hJ hM (hw.sources 1) hL
    hplane ha ht ?_
  intro u Q P h hz hn η C hη hη' hC hg ho
  obtain ⟨hi, hres, htest⟩ := hd u Q P h hz hn η C hη hη' hC hg ho
  have hT := Unit.tendsto_T hν hS hp hs
  exact ⟨(sampleTests_iff_ratios hS h hT zero_le_one hz (axis_limit hν hS hp h hT zero_le_one)
    ho hg.growth (inv_pos.mpr (zero_lt_one.trans_le hC))).mp hi, hres, htest⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

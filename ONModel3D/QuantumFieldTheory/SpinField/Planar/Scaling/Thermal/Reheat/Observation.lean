module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Block

/-! On a heated orbit with scaling endpoints, one countable test on
the original lattice characterizes conformality. The test patch and
favorable block lengths are independent of the choice of endpoint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}
  {η c C : ℝ} {V : Set (Point 2)}

theorem blockTests_iff_conformal (hS : IsRawField S)
    (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos (profile P)) (ho : Orbit P (profile P) η)
    (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (hopen : IsOpen V) (hne : V.Nonempty) (h₀ : 0 ∉ V)
    (hs : ∀ Y ∈ Infrared.cluster P (profile P), ∃ Δ, Scales Y Δ) :
    BlockTests T q u h.pos V ↔
      ∀ Y ∈ Infrared.cluster P (profile P), ∀ Δ, Scales Y Δ → Conformal (componentKernel Y) Δ := by
  constructor
  · intro hb
    have hm := ho.flow_mem hS h hT hq hz hl hg hc
    exact (sampleTests_iff_conformal hS h hT hq hz hl ho hg hc).mp
      (hb.recurrent.sample hopen hne h₀ hS ho hg hc hC hm)
  intro hf
  refine BlockTests.of_conformal hS h hT hq hz hl ho hg hc ?_ h₀
  intro Y hY
  obtain ⟨d, hd⟩ := hs Y hY
  exact ⟨d, hd, hf Y hY d hd⟩

variable {e : FieldLaw 2 → ℝ → ℝ} {Z A D : FieldLaw 2 → ℝ}
  {B K H E r J M : ℝ} {L : ℕ}

theorem Input.of_blocks (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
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
          (∃ V : Set (Point 2), IsOpen V ∧ V.Nonempty ∧ 0 ∉ V ∧
            BlockTests (Unit.T ν) 1 u h.pos V) ∧
          ResolutionTests S (h.lattice hS) P η ∧
          ∃ d > (0 : ℝ), 3/2 - η ≤ 2*d ∧
            Heat.DipoleTests h hν hS hp (Unit.tendsto_T hν hS hp hs) zero_lt_one
              ho.strict.relative d) :
    Input ν S p hS := by
  refine of_samples hν hS hp hs hB hf hw hJ hM hL hplane ha ht ?_
  intro u Q P h hz hn η C hη hη' hC hg ho
  obtain ⟨⟨_, hopen, hne, h₀, hb⟩, hres, htest⟩ := hd u Q P h hz hn η C hη hη' hC hg ho
  have hT := Unit.tendsto_T hν hS hp hs
  have hC' := zero_lt_one.trans_le hC
  have hm := ho.flow_mem hS h hT zero_le_one hz (axis_limit hν hS hp h hT zero_le_one)
    hg.growth (inv_pos.mpr hC')
  exact ⟨hb.recurrent.sample hopen hne h₀ hS ho hg.growth (inv_pos.mpr hC') hC' hm,
    hres, htest⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Law

/-! Positive magnetic observations for the homogeneous dose of
`xy-cft/dose/whole.md`. The heated law uses the original critical probe
normalization. All coefficients in the forest estimate are computed at
criticality. The thermal exponent may depend on the critical cluster law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate (Cost)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {q Δ C : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2} {s : Set ℝ}

/-- The actual thermal denominator is the square root of a transverse
bond covariance times the volume. Only its upper dimension edge is used. -/
theorem actual_anchor (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hs : Unit.OnClusters ν S p s) (he : ∀ e ∈ s, e < 11/4)
    (ha : OneArm ν) (hf : ∀ᶠ M in atTop, Forest ν (Unit.T ν) M)
    (hq : 0 ≤ q) (h : HeatedLimit ν S p (Unit.T ν) q u Q P)
    (hd : Scales Q Δ) (hΔ : Δ < 3/2) :
    Reheat.Anchor ν S p (Unit.T ν) q u h.pos := by
  obtain ⟨e,he',hr⟩ := hs.ratio h.strict h.critical
  exact anchor hν hS hp (hs.tendsto_T hν hS hp he) (by linarith only [he e he'] : 0 < 3-e)
    hr ha hf hq h hd hΔ

/-- In the original probe unit, all real nonzero tests are nondegenerate,
and every separated axial point has a strictly positive limit. The mass
bound is uniform on the indicated compact interval of doses. -/
theorem actual (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hs : Unit.OnClusters ν S p s) (he : ∀ e ∈ s, e < 11/4)
    (hC : 0 < C)
    (hc : ∀ᶠ k in atTop, Cost betaChi (box (4*k)) (box k) (cubeWall (4*k)) C)
    (hf : ∀ᶠ M in atTop, Forest ν (Unit.T ν) M)
    (hq : 0 ≤ q) (h : HeatedLimit ν S p (Unit.T ν) q u Q P)
    (hd : Scales Q Δ) (hΔ : Δ < 3/2) :
    IsNondegenerate P ∧ P.toMeasure ≠ Measure.dirac (0 : Field 2) ∧
      (∀ r > (0 : ℝ), 0 < Reheat.profile P r ∧
        Tendsto (fun i => Reheat.value ν S p (Unit.T ν) q (u i) (h.pos i) r)
          atTop (𝓝 (Reheat.profile P r))) ∧
      ∃ B : ℝ, ∀ᶠ i in atTop, ∀ t ∈ Set.Icc 0 q, rate betaChi (Unit.T ν) m (u i) t < B := by
  have hT := hs.tendsto_T hν hS hp he
  have ha := actual_anchor hν hS hp hs he (oneArm_of_cost hν hC hc) hf hq h hd hΔ
  have hn := Reheat.nondegenerate hS h hT hq ha
  exact ⟨hn,FirstZero.Ball.law_ne_zero hn, fun r hr =>
    ⟨profile_positive hν hS hp h hT hq ha hr,Reheat.axis_limit hν hS hp h hT hq r hr⟩,
    rate_upper hν hS hp h hT hq ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose

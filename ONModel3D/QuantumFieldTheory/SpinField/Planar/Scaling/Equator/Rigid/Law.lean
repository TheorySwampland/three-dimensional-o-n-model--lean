module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Higher
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.Tactic.Linarith

/-! Two uses of the axis reading. Stationary measures concentrate on
the exact power-law two-point locus before higher moments are known.
After transport of the remaining even words, the same reading supplies
the fixed-law criterion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Critical.Interaction Collision MeasureTheory NonGaussian Set Orbit Law

variable {ν : State} {S : LatticeFamily} {p : RealTest} {ρ : Measure ℝ} [SFinite ρ]
    {w : ℝ → ℝ} {η r : ℝ} {m δ : FieldLaw 2 → ℝ}

def Calibrated (P : FieldLaw 2) (d : ℝ) :=
  Stress.UnitCovariance (P.map fun ω => (Real.sqrt (line P 1))⁻¹ • ω) d

/-- The inputs with a common choice of frequency window. The disk
and strip comparisons are used only on the angular equality set. -/
structure Experiment (ν : State) (S : LatticeFamily) (p : RealTest) (ρ : Measure ℝ)
    (w : ℝ → ℝ) (δ : FieldLaw 2 → ℝ) : Prop where
  moment : Moment ρ
  window : ∀ P ∈ clusterLaws ν S p, Spectrum (axialSpectrum P) w
  regular : ∀ P ∈ clusterLaws ν S p, Density (profile (axialSpectrum P) w)
  continuous : ContinuousOn (initialMass w) (clusterLaws ν S p)
  compare : ∀ P ∈ equality (clusterLaws ν S p) (timeAct p) δ,
    Comparison ρ (axialSpectrum P) w

namespace Experiment

variable (h : Experiment ν S p ρ w δ) (hg : Growth ν η)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hr : 0 < r)

include h hν hS hp

omit [SFinite ρ] in
theorem continuousOn : ContinuousOn (axialReading ρ w) (clusterLaws ν S p) :=
  continuousOn_axialReading hν hS hp h.moment h.window h.regular h.continuous

include hr

theorem mono (P : FieldLaw 2) (hP : P ∈ equality (clusterLaws ν S p) (timeAct p) δ) :
    axialReading ρ w P ≤ axialReading ρ w (timeAct p r P) :=
  axialReading_le hν hS hp hP.1 h.moment (h.window _ hP.1) (h.regular _ hP.1)
    (h.compare P hP) hr.le

include hg

theorem equality_case (P : FieldLaw 2) (hP : P ∈ equality (clusterLaws ν S p) (timeAct p) δ)
    (he : axialReading ρ w (timeAct p r P) = axialReading ρ w P) :
    let d := (3 - axialReading ρ w P) / 2
    1 / 2 + η / 2 ≤ d ∧ d ≤ 3 / 4 - η / 2 ∧ 0 < line P 1 ∧ Calibrated P d ∧
      (Higher P d → Scales P d) :=
  magnetic_equality hg hν hS hp hP.1 h.moment (h.window _ hP.1) (h.regular _ hP.1)
    (h.compare P hP) hr he

theorem stationary (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (hu : UpperSemicontinuousOn m (clusterLaws ν S p))
    [MeasurableSpace ↥(clusterLaws ν S p)] [BorelSpace ↥(clusterLaws ν S p)]
    {π : Measure ↥(clusterLaws ν S p)} [IsFiniteMeasure π]
    (hπ : MeasurePreserving ((probe_evolution hν hS hp hi hu).restrict r) π π) :
    ∀ᵐ P ∂π, P.val ∈ equality (clusterLaws ν S p) (timeAct p) δ ∧
      let d := (3 - axialReading ρ w P.val) / 2
      1 / 2 + η / 2 ≤ d ∧ d ≤ 3 / 4 - η / 2 ∧ 0 < line P.val 1 ∧ Calibrated P.val d := by
  have he := (probe_evolution hν hS hp hi hu).ae_equality hr hπ
  have hd := (continuousOn_iff_continuous_domRestrict.mp (h.continuousOn hν hS hp)).measurable
  have hs := ae_step hπ hd (he.mono fun P hP => h.mono hν hS hp hr P.val hP)
  filter_upwards [he, hs] with P hP he'
  obtain ⟨hl, hr', hp', hh, _⟩ := h.equality_case hg hν hS hp hr P.val hP he'
  exact ⟨hP, hl, hr', hp', hh⟩

theorem power_exists (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (hu : UpperSemicontinuousOn m (clusterLaws ν S p)) :
    ∃ P ∈ equality (clusterLaws ν S p) (timeAct p) δ,
      let d := (3 - axialReading ρ w P) / 2
      1 / 2 + η / 2 ≤ d ∧ d ≤ 3 / 4 - η / 2 ∧ 0 < line P 1 ∧ Calibrated P d := by
  have := clusterLaws_metrizable hν hS hp
  let : MeasurableSpace ↥(clusterLaws ν S p) := borel _
  let : BorelSpace ↥(clusterLaws ν S p) := ⟨rfl⟩
  have : CompactSpace ↥(clusterLaws ν S p) :=
    isCompact_iff_compactSpace.mp (clusterLaws_compact hν hS hp)
  have : Nonempty ↥(clusterLaws ν S p) := (cluster_nonempty hν hS hp).to_subtype
  obtain ⟨π, hπ, _, _⟩ := exists_measurePreserving_probabilityMeasure
    ((probe_evolution hν hS hp hi hu).continuous_restrict r)
  obtain ⟨P, hP⟩ := (h.stationary hg hν hS hp hr hi hu hπ).exists
  exact ⟨P.val, hP⟩

variable (hh : ∀ P ∈ equality (clusterLaws ν S p) (timeAct p) δ,
    ∀ d : ℝ, 1 / 2 < d → d < 3 / 4 → 0 < line P 1 → Calibrated P d → Higher P d)

include hh

theorem scales (P : FieldLaw 2) (hP : P ∈ equality (clusterLaws ν S p) (timeAct p) δ)
    (he : axialReading ρ w (timeAct p r P) = axialReading ρ w P) :
    Scales P ((3 - axialReading ρ w P) / 2) := by
  obtain ⟨hl, hu, hc, hv, hf⟩ := h.equality_case hg hν hS hp hr P hP he
  exact hf (hh P hP _ (by linarith only [hg.gap, hl]) (by linarith only [hg.gap, hu]) hc hv)

theorem axis : Axis (clusterLaws ν S p) (timeAct p) δ (axialReading ρ w) r :=
  axis_of_scales hν hS hp hr (h.continuousOn hν hS hp) (h.mono hν hS hp hr)
    fun P hP he => ⟨_, h.scales hg hν hS hp hr hh P hP he⟩

end Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end

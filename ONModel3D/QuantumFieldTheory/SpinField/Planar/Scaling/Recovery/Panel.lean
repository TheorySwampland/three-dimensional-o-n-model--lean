module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Panel.Predict

/-! A panel chosen by information loss predicts every bounded mark
in the mirror cube. The panel is independent of the choice of mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Panel

open Critical NonGaussian MeasureTheory Filter Scaling.Equator.Window Stress.Fixed
open Stress.Fixed.Construction.Displacement.Report
open White.Predict (Coord vector)
open Gap.Report (Test)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
local notation "Ω" => SpinConfiguration 2

def radius (a : Spacing) := 4 * ⌈a.val⁻¹⌉₊

def mass (ν : ProbabilityMeasure Ω) (a : Spacing) := boxSum ν (2 * (3 * radius a))

def Noisy (ν : ProbabilityMeasure Ω) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ M : ℝ, 0 < M ∧ ∀ᶠ a : Spacing in atBot,
    ∃ Y : Ramp.Panel, (Y.support : Set Site) ⊆ location a ⁻¹' cube ∧
      (∀ x ∈ Y.support, Y.weight x ∈ Set.Icc 0 M) ∧
      ∀ F : Ω → ℝ, Test F 1 → DependsOn F (axisReflection 0 0 '' (location a ⁻¹' cube)) →
        ∃ (Z : Ω → ℝ) (q : Gaussian.Table (Coord Y) → ℝ),
          Test Z 1 ∧ Prediction.Represents ν (location a ⁻¹' cube) F Z ∧ Test q 1 ∧
          (∫ σ, |Z σ - Gaussian.smooth q (vector (mass ν a) Y σ)| ∂ν.toMeasure) ≤ d

theorem noisy {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν)
    (hs : Recovery.Layer.Shield ν) : Noisy ν := by
  intro d hd
  obtain ⟨M,hM,hm⟩ := hs (d^4/8) (by positivity)
  refine ⟨M,hM,?_⟩
  filter_upwards [hm] with a ha
  obtain ⟨A,B,Y,hA,hB,hd',hy,hY,hc⟩ := ha
  refine ⟨Y,hy,hY.2,fun F hf hb => ?_⟩
  obtain ⟨Z,q,hZ,he,hq,hq'⟩ := predict hν hY.1 hd' hd hc hf (hb.mono hB)
  exact ⟨Z,q,hZ,fun U hu h => he U hu (h.mono hA),hq,hq'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Panel
end

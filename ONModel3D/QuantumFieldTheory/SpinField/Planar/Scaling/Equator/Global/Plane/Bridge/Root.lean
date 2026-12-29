module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Table

/-! # Bounded square roots of the finite conditional densities -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge

open Filter MeasureTheory Set
open scoped Topology
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open UniqueCFT.Entropy
open NonGaussian (betaChi)
open CenterPlane
open Stiffness.Markov (level lower upper given mirror reindex)

variable {s t u : Finset Bit} {ν : ProbabilityMeasure (SpinConfiguration 2)}

namespace Bits

variable {W : Config → ℝ}

def root (ν : ProbabilityMeasure Config) (W : Config → ℝ) (s : Finset Bit) (σ : Config) :=
  Real.sqrt (ν.toMeasure[W | table s] σ)

theorem measurable_root (ν : ProbabilityMeasure Config) (W : Config → ℝ) (s : Finset Bit) :
    Measurable (root ν W s) :=
  (stronglyMeasurable_condExp.mono (table_le s)).measurable.sqrt

theorem dominate (hc : Continuous W) (ν : ProbabilityMeasure Config) :
    ∃ C : ℝ, ∀ s : Finset Bit, ∀ᵐ σ ∂ν.toMeasure, ‖root ν W s σ‖ ≤ C := by
  obtain ⟨M,hm⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hi : Integrable W ν.toMeasure := hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨Real.sqrt M,fun s => ?_⟩
  have hb := condExp_mono (m := table s) hi (integrable_const M)
    (.of_forall fun σ => (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hm σ trivial)))
  rw [condExp_const (table_le s)] at hb
  exact hb.mono fun σ hσ => by
    rw [root,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt hσ

theorem integrable_root (hc : Continuous W) (ν : ProbabilityMeasure Config) (s : Finset Bit) :
    Integrable (root ν W s) ν.toMeasure := by
  obtain ⟨C,h⟩ := dominate hc ν
  exact (integrable_const C).mono' (measurable_root ..).aestronglyMeasurable (h s)

end Bits

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge
end

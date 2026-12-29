module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Finite
import Mathlib.Tactic.Positivity

/-! Finiteness of separated disk readings under interior approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Contact

open Filter MeasureTheory Set Real StatisticalMechanics Metric
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t x : ℕ → ℝ}
  {U : Ultrafilter ℕ} {s u v : ℝ} {e : ℝ → ℝ}

open PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}

/-- A compact disk probe is separated by a fixed physical gap.
Only the lower approximation is needed for its finiteness. -/
theorem finite (hΩ : ‖Ω‖ = 1) (ht : Tendsto t U atTop)
    (hx : Tendsto x U (𝓝 s)) {R : Set ℂ} (hw : Sweep.Window R)
    {a b : ℝ} (hi : closure R ⊆ openWing (exp s) a b)
    (ω : ℕ → Circle × ℂ)
    (hs : Light.Strong (Light.mesh U) ((test t ω R).joint (center t x ω)) Ω
      (M R) (M (ball 0 (exp s)))) :
    FiniteInfo Ω (M R) (M (ball 0 (exp s))) := by
  obtain ⟨K,hk⟩ := size t ω hw
  obtain ⟨d,hd,he⟩ := distance t ω hx hw hi
  exact Light.finite (a := fun i => test t ω R i 0) (C := center t x ω)
    hΩ (tendsto_exp_atTop.comp ht) hd ω (R := K) (.of_forall hk) he hs

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.First
public import UniqueCFT.Entropy.FiniteArm.Spatial
public import UniqueCFT.Entropy.FiniteArm.Extension
import Mathlib.Tactic.Positivity

/-! Transfer the finite-contact law to the unit-radius net. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Scale

open Set Real Metric
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse
open UniqueCFT.Entropy UniqueCFT.Entropy.Pulse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N : Net H} {Ω : H} {s r a b : ℝ}

open Sweep PulseWord.Algebra FiniteArm
open StatisticalMechanics Filter MeasureTheory
open NonGaussian (betaChi)
open scoped ENNReal

theorem cut (N : Net H) (Ω : H) (s a b : ℝ) :
    cutContact Ω (planeNet (units N s)) 1 0 a b =
      cutContact Ω (planeNet N) (exp s) 0 (a*exp s) (b*exp s) := by
  simp only [cutContact,diskAt_zero,leftAt_zero,rightAt_zero,leftArm,rightArm,
    Scale.disk,Scale.wing,mul_neg,mul_zero,mul_comm (exp s) a,mul_comm (exp s) b]

theorem contact (N : Net H) (Ω : H) (s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    netContact Ω (planeNet (units N s)) 1 a b =
      netContact Ω (planeNet N) (exp s) (a*exp s) (b*exp s) := by
  rw [netContact_eq _ _ _ ha hb,netContact_eq _ _ _ (by positivity) (by positivity),cut]

variable [TopologicalSpace.SeparableSpace H]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ} {U : Ultrafilter ℕ}

theorem finite (hp : Contact.Probes Ω (planeNet N) t U)
    (hν : IsFreeBoundaryState betaChi ν) (hΩ : ‖Ω‖ = 1)
    (hm : PlanarLocal (planeNet N)) (hU : (U : Filter ℕ) ≤ atTop)
    (ht : Tendsto t U atTop) (hs : RegularRadius Ω (planeNet N) (exp s))
    (hn : StraightNet Ω (planeNet (units N s)) 1) :
    FiniteContact (units N s) Ω 1 := by
  have hu (u : ℝ) (h : 0 < u) : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧
      ∀ v : ℝ, 0 < v → cutContact Ω (planeNet (units N s)) 1 0 u v ≤ D := by
    obtain ⟨D,hD,hd⟩ := hp.first hν hΩ hm hU ht hs (u*exp s) (by positivity)
    refine ⟨D,hD,fun v hv => ?_⟩
    rw [cut]
    exact hd _ (by positivity)
  refine ⟨Law.of_net hn hΩ hu,?_⟩
  intro u v ha hb
  obtain ⟨D,hD,hd⟩ := hu _ ha
  exact ne_top_of_le_ne_top hD (hd _ hb)

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end

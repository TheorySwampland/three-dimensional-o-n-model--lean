module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Trial
import Mathlib.Tactic.Positivity

/-! The measured arm controls positive-length contacts against any finite second arm. -/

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

open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Net)

variable {N : Net H}

/-- The first arm is held at any positive length. The second can
then be arbitrarily long, with no price for the initial derivative. -/
theorem Probes.first (hp : Probes Ω (planeNet N) t U)
    (hν : IsFreeBoundaryState betaChi ν) (hΩ : ‖Ω‖ = 1)
    (hm : PlanarLocal (planeNet N)) (hU : (U : Filter ℕ) ≤ atTop)
    (ht : Tendsto t U atTop) (hs : RegularRadius Ω (planeNet N) (exp s)) :
    ∀ a : ℝ, 0 < a → ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ b : ℝ, 0 < b → cutContact Ω (planeNet N) (exp s) 0 a b ≤ B := by
  obtain ⟨e,_,_,he⟩ := arm_limit hν (fun i => t i+s) U
  have hE : ArmLimit (entropy ν) t U (fun _ => s) e := he
  have hq := hE.ordered hν
  intro a ha
  let u := a / exp s
  have hu : 0 < u := div_pos ha (exp_pos _)
  refine ⟨ENNReal.ofReal (e u), ENNReal.ofReal_ne_top, fun b hb => ?_⟩
  let v := b / exp s
  have hv : 0 < v := div_pos hb (exp_pos _)
  have h₁ := hq.arm hv (show 0 < u+v from add_pos hu hv) (le_add_of_nonneg_left hu.le)
  change v * (e v / v) ≤ (u+v)*(e (u+v)/(u+v)) at h₁
  rw [mul_div_cancel₀ _ hv.ne',mul_div_cancel₀ _ (add_pos hu hv).ne'] at h₁
  have h₂ := contact_bound hν hU (tendsto_const_nhds (x := s)) hE hu hv hΩ hm
    (exhausts N Ω) (hp.detected hΩ hm ht hs tendsto_const_nhds hu hv)
  rw [show u * exp s = a from div_mul_cancel₀ _ (exp_pos _).ne',
      show v * exp s = b from div_mul_cancel₀ _ (exp_pos _).ne'] at h₂
  exact h₂.trans (ENNReal.ofReal_mono (sub_le_iff_le_add.mpr (add_le_add le_rfl h₁)))

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end

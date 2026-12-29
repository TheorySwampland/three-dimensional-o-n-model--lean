module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Plane
public import UniqueCFT.Conformal.Pressure.NotchRadius
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Positivity

/-! A single set of full measure for disk duality and every dyadic tube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Scale

open Set Real Filter MeasureTheory
open UniqueCFT.Geometry.Wedge UniqueCFT.Entropy UniqueCFT.Entropy.Pulse
open Sweep
open scoped Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {s : ℝ}

theorem exterior_smul (N : Net H) (s : ℝ) (A : Set ℂ) :
    planeNet (units N s) (closure A)ᶜ = planeNet N (closure (exp s • A))ᶜ := by
  rw [plane_smul, closure_smul₀']
  · congr 1
    ext z
    rw [mem_smul_set_iff_inv_smul_mem₀ (exp_pos s).ne',mem_compl_iff,mem_compl_iff,
      mem_smul_set_iff_inv_smul_mem₀ (exp_pos s).ne']
  · exact (exp_pos _).ne'

theorem outer (ho : Notch.Outer (planeNet N)) (s : ℝ) :
    Notch.Outer (planeNet (units N s)) := by
  intro A B hb ht hn hi
  rw [exterior_smul, plane_smul]
  refine ho (hb.smul₀ _) (ht.smul₀ (exp_pos s).ne') (hn.image _) ?_
  rw [closure_smul₀' (exp_pos s).ne']
  exact image_mono hi

theorem tube_smul (s L : ℝ) :
    exp s • tube 1 0 L = tube (exp s) 0 (exp s * L) := by
  ext z
  obtain ⟨x,rfl⟩ := (MulAction.surjective₀ (exp_pos s).ne' :
    Function.Surjective (exp s • · : ℂ → ℂ)) z
  rw [smul_mem_smul_set_iff₀ (exp_pos s).ne']
  simpa only [mul_one,mul_zero] using
    (scale_tube (z := x) (r := 1) (a := 0) (b := L) (exp_pos s)).symm

theorem good {h : ℝ} {w : PulseWord.Path}
    (hg : GoodTube (planeNet N) (exp s) (duration (exp s * h) w)) :
    GoodTube (planeNet (units N s)) 1 (duration h w) := by
  rw [GoodTube,plane_smul,exterior_smul,tube_smul]
  rwa [duration, mul_left_comm (exp s)]

variable [TopologicalSpace.SeparableSpace H]

theorem radii (ho : Notch.Outer (planeNet N)) :
    ∀ᵐ s : ℝ, ∀ (n : ℕ) (w : PulseWord.Path),
      GoodTube (planeNet (units N s)) 1 (duration ((1/2:ℝ)^n) w) := by
  refine ae_all_iff.mpr fun n => ?_
  have hp : 0 < (1/2:ℝ)^n := by positivity
  have he := countable_bad_mesh ho (planeNet_monotone N) (fun r => r * (1/2:ℝ)^n)
    (fun _ _ _ _ h => mul_le_mul_of_nonneg_right h hp.le)
  apply ae_iff.mpr
  refine measure_mono_null ?_ ((he.preimage exp_injective).measure_zero volume)
  intro s hs
  obtain ⟨w,hw⟩ := not_forall.mp hs
  exact ⟨exp_pos _, (mul_pos (exp_pos _) hp).le, w, fun hg => hw (good hg)⟩

omit [TopologicalSpace.SeparableSpace H] in
theorem disk_dual {M : Set ℂ → VonNeumannAlgebra H} {h : ℝ}
    (hg : GoodTube M 1 (duration h [])) :
    (M (Metric.ball 0 1)).commutant ≤ M (closure (Metric.ball 0 1))ᶜ := by
  simpa only [GoodTube,duration_nil,tube_singleton,Complex.ofReal_zero] using hg

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end

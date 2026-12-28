module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! One ordinary diagonal value of the radial expansion at a larger
radius supplies the moment needed to differentiate the crossing laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open MeasureTheory Filter Real
open scoped Topology

theorem phase_strictMono : StrictMono phase := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(phase_deriv t).deriv, speed]
  exact mul_pos (by positivity) (div_pos (by positivity) (root_pos t))

/-- On the diagonal the Fourier index cancels. -/
theorem mixed_diagonal (Δ t : ℝ) (x : ℝ × ℕ) :
    mixed Δ (0, 0) (t, t) x = exp (2 * phase t * x.1 - 4 * Δ * t) := by
  have hc : ∀ m : ℝ, leg Δ (x.1 + m) t * leg Δ (x.1 - m) t =
      exp (2 * phase t * x.1 - 4 * Δ * t) := by
    intro m
    rw [leg, leg, ← exp_add]
    congr 1
    ring
  have hone : angular x.2 (fun _ => 1) = 1 := by
    simpa only [pow_zero, moment] using angular_pow x.2 0 (by omega)
  simp only [mixed, iteratedDeriv_zero, hc]
  simpa only [mul_one, hone] using
    angular_mul x.2 (exp (2 * phase t * x.1 - 4 * Δ * t)) (fun _ => 1)

namespace Spectrum

/-- Convergence of each of the original diagonal radial integrals at
some strictly positive log-odds parameter. -/
def Diagonal (ν : Spectrum) (Δ : ℝ) : Prop :=
  ∀ g, ∃ t > (0 : ℝ), Integrable (mixed Δ (0, 0) (t, t)) (ν g)

variable {ν : Spectrum} {Δ e : ℝ}

theorem Diagonal.room (h : Diagonal ν Δ) : Room ν := by
  intro g
  obtain ⟨t, ht, hI⟩ := h g
  have hp : 0 < phase t := phase_zero ▸ phase_strictMono ht
  refine ⟨2 * phase t, by positivity, ?_⟩
  have he : (fun x : ℝ × ℕ => exp (2 * phase t * x.1)) =
      fun x => exp (4 * Δ * t) * mixed Δ (0, 0) (t, t) x := by
    funext x
    rw [mixed_diagonal, ← exp_add, add_sub_cancel]
  rw [he]
  exact hI.const_mul _

theorem Room.diagonal (h : Room ν) (hs : Supported ν) (Δ : ℝ) : Diagonal ν Δ := by
  intro g
  have ht : Tendsto (fun t : ℝ => (t, t)) (𝓝[>] 0) (𝓝 (0 : ℝ × ℝ)) :=
    (continuous_id.prodMk continuous_id).continuousWithinAt
  obtain ⟨t, hI, ht⟩ := ((ht.eventually (h.integrable hs Δ (0, 0) g)).and
    (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  exact ⟨t, ht, hI⟩

theorem Reflects.upper_of_diagonal (h : Reflects ν Δ) (hs : Supported ν) (hd : Diagonal ν Δ)
    (hl : 1 / 2 < Δ) (hu : Δ ≤ 3 / 4) (he : ∀ᵐ x ∂ν .singlet, e ≤ x.1) :
    e < min (4 * Δ) (11 / 4) :=
  h.strict_upper hs hd.room hl hu he

end Spectrum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

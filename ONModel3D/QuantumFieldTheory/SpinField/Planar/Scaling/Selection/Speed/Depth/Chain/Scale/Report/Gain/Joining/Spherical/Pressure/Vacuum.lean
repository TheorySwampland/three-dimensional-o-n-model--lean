module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Activity
import Mathlib.Tactic.Positivity

/-! Eliminate the scalar pressure in an ordinary layer. At the last
level the remaining scalar partition itself supplies the exponential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical

variable {I E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Gas I} {s : Finset I} {a : V → I → ℝ} {A : E → I → ℂ}
    {r B C L : ℝ} {n : ℕ} {g : V →L[ℝ] V}

variable {X R : Type*} [CommRing R] [Algebra ℝ R]
    {J : V →L[ℝ] E} {U : I → Finset X}

def corrected (G : Gas I) (s : Finset I) (a : I → ℝ) (F : I → R) (φ : R →ₗ[ℝ] ℝ) :=
  ∑ b ∈ G.families s, ∑ q ∈ (G.marked s b).powerset,
    (∏ f ∈ q, G.adjustment a f) * φ (∏ i ∈ b, (F i - algebraMap ℝ R (a i)))

namespace Activity

variable (h : Activity G s a g J A U r B C L n)
include h

theorem last {v : V} (hv : ‖v‖ ≤ r+r) :
    G.partition (a v) s = exp (n * (G.pressure (a v) s / n)) := by
  obtain ⟨w,hw⟩ := h.real_small hv
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.count.ne'
  rw [mul_div_cancel₀ _ hn,Gas.pressure,Real.exp_log hw.positive]

theorem clear {v : V} (hv : ‖v‖ ≤ r+r) (F : I → R) (φ : R →ₗ[ℝ] ℝ) :
    φ (G.partition F s) = exp (n * (G.pressure (a v) s / n)) * corrected G s (a v) F φ := by
  obtain ⟨w,hw⟩ := h.real_small hv
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.count.ne'
  rw [mul_div_cancel₀ _ hn,hw.evaluate]
  rfl

theorem step {F : V → I → R} (φ : R →ₗ[ℝ] ℝ) {W : Type*} {T : V → W} (Z : W → ℝ)
    (hT : ∀ v, ‖v‖ ≤ r+r → corrected G s (a v) (F v) φ = Z (T v)) :
    ∀ v, ‖v‖ ≤ r+r → φ (G.partition (F v) s) =
      exp (n * (G.pressure (a v) s / n)) * Z (T v) := by
  intro v hv
  rw [h.clear hv,hT v hv]

end Activity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end

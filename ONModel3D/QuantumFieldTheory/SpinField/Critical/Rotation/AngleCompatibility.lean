module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.AngleExp
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Real-axis equality of nested projections persists holomorphically.
Pythagoras then gives the vertical norm identity for differences
of the spectral-window curves, not only for one window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open Set Filter
open scoped Topology

namespace AngleGram

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H} {r : ℝ} {V : ℝ → H}

def strip (r : ℝ) : Set ℂ := Complex.re ⁻¹' Ioo (-r) r

theorem strip_open (r : ℝ) : IsOpen (strip r) := isOpen_Ioo.preimage Complex.continuous_re

theorem strip_connected (r : ℝ) : IsPreconnected (strip r) :=
  ((convex_Ioo (-r) r).linear_preimage Complex.reCLM.toLinearMap).isPreconnected

theorem strip_identity {f g : ℂ → H} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (strip r)) (hg : DifferentiableOn ℂ g (strip r))
    (he : ∀ t ∈ Ioo (-r) r, f t = g t) : EqOn f g (strip r) := by
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    have hm : MapsTo Complex.ofReal {(0 : ℝ)}ᶜ {((0 : ℝ) : ℂ)}ᶜ :=
      fun _ hx h => hx (Complex.ofReal_injective h)
    exact Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin hm
  have h0 : (0:ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr,hr⟩
  have hv : ∀ᶠ x : ℝ in 𝓝[≠] 0, x ∈ Ioo (-r) r :=
    eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioo.mem_nhds h0)
  exact (hf.analyticOnNhd (strip_open r)).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd (strip_open r)) (strip_connected r) (show (0:ℂ) ∈ strip r from h0)
      (ht.frequently ((hv.mono he).frequently))

structure BandData (hA : IsSelfAdjoint A) (r : ℝ) (V : ℝ → H) : Prop where
  pos : 0 < r
  continuous : ContinuousOn V (Ioo (-r) r)
  trace : ∀ m : ℕ, ∀ a ∈ Ioo (-r) r, bandCurve hA V m a = project hA m (V a)

namespace BandData

variable {hA : IsSelfAdjoint A} (h : BandData hA r V)
include h

theorem nested {m n : ℕ} (hmn : m ≤ n) {z : ℂ} (hz : z ∈ strip r) :
    project hA m (bandCurve hA V n z) = bandCurve hA V m z := by
  apply strip_identity h.pos
    ((project hA m).differentiable.comp (bandCurve_diff hA V n)).differentiableOn
    (bandCurve_diff hA V m).differentiableOn _ hz
  intro t ht
  simp only [Function.comp_apply,h.trace _ _ ht,project_nested hA hmn]

theorem dist_of_le {m n : ℕ} (hmn : m ≤ n) {z : ℂ} (hz : z ∈ strip r) :
    dist (bandCurve hA V n z) (bandCurve hA V m z) =
      dist (project hA n (V z.re)) (project hA m (V z.re)) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  have ht : z.re ∈ Ioo (-r) r := hz
  rw [dist_eq_norm,dist_eq_norm,← h.nested hmn hz,
    ← project_nested hA hmn (V z.re),project_diff_sq,project_diff_sq,
    h.nested hmn hz,project_nested hA hmn,bandCurve_norm,bandCurve_norm hA V m,
    h.trace n z.re ht,h.trace m z.re ht]

theorem dist_eq (m n : ℕ) {z : ℂ} (hz : z ∈ strip r) :
    dist (bandCurve hA V n z) (bandCurve hA V m z) =
      dist (project hA n (V z.re)) (project hA m (V z.re)) := by
  rcases le_total m n with hmn|hnm
  · exact h.dist_of_le hmn hz
  · rw [dist_comm,h.dist_of_le hnm hz,dist_comm]

end BandData

end AngleGram

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end

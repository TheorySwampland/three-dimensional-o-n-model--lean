module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Inlet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Cases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Collect just the one-cell data needed at every depth, with an
explicit error on the microscopic correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

open Atlas
open QFTInfra.Foundation (Point)

namespace Tower

variable {n b m : ℕ} {W E Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k K M D C c κ μ a τ γ σ : ℝ}

open QFTInfra.Foundation (Point)

variable {q : W →L[ℝ] E} {s j : E →L[ℝ] W} {T : Point 2 → W →L[ℝ] W}
    {e : ℝ}


structure Ready (b : ℕ) (γ c C K e : ℝ) (q : W →L[ℝ] E) (s j : E →L[ℝ] W)
    (T : Point 2 → W →L[ℝ] W) : Prop where
  cell : Realizes b γ c C q s T
  read : ‖q‖ ≤ K
  write : ‖s‖ ≤ K
  initial : ‖j‖ ≤ K
  correction : ‖1 - q.comp j‖ ≤ 1/2
  error : K^2 * (‖1 - q.comp j‖ * 2) ≤ e

section

variable {I : Type*} {l : Filter I} {J : I → E →L[ℝ] W}
    {F : I → Point 2 → W →L[ℝ] W}

def initialCost (q : W →L[ℝ] E) (s j : E →L[ℝ] W) :=
  max ‖q‖ (max ‖s‖ (‖j‖+1))

theorem ready (h : Tendsto J l (𝓝 j)) (hj : ∀ y, q (j y) = y)
    (hk : initialCost q s j ≤ K) (he : 0 < e)
    (hF : ∀ᶠ v in l, Realizes b γ c C q s (F v)) :
    ∀ᶠ v in l, Ready b γ c C K e q s (J v) (F v) := by
  obtain ⟨hq,hu⟩ := max_le_iff.mp hk
  obtain ⟨hs,hj'⟩ := max_le_iff.mp hu
  filter_upwards [hF,eventually_exact q j h hj (by linarith : ‖j‖ < K) he]
    with v hv hw
  exact ⟨hv,hq,hs,hw.1,hw.2.1,hw.2.2⟩

end

structure Budget (b : ℕ) (γ c κ C k K μ D σ τ a : ℝ) : Prop where
  ratio : 0 < b
  unitCost : 0 ≤ k
  unitBound : k ≤ K
  inverse : budget C κ ≤ K
  high : k^2*C ≤ D
  density : 0 < κ
  span : 0 ≤ c
  magnify : 24 ≤ μ
  radius : 0 < a
  rate : 0 ≤ τ
  cut : τ ≤ log 2
  positive : 0 < σ
  gap : 6*σ ≤ γ-3
  room : Room b D σ K

theorem Budget.guide (h : Budget b γ c κ C k K μ D σ τ a) (f : Kernel W E b γ c C)
    (z : Z → Space) (p : Choice b c κ) : Guide f k K μ D τ a z p :=
  ⟨h.ratio,h.unitCost,h.unitBound,h.inverse,h.high,h.density,h.span,h.magnify,
    h.radius,h.rate,h.cut⟩

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end

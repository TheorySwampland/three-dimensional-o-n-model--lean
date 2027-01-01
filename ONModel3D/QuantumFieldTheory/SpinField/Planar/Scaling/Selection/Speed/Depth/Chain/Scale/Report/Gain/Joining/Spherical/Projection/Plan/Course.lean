module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Ready
import Mathlib.Tactic.Linarith

/-! Choose the projection budget before taking a large block. After
the length is fixed, the input correction can be made arbitrarily
small by restricting the common parameter neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open QFTInfra.Foundation (Point)

namespace Tower

variable {I E W E' W' : Type} [TopologicalSpace I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup W'] [NormedSpace ℝ W']
    {x : I} {N : ℕ} {γ δ σ k e c C R K μ D τ a : ℝ}

structure Course (I E W : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] where
  q : W →L[ℝ] E
  s : E →L[ℝ] W
  j : I → E →L[ℝ] W
  T : ℕ → I → Point 2 → W →L[ℝ] W

namespace Course

variable (f : Course I E W)

def Printed (x : I) (N : ℕ) (γ : ℝ) : Prop :=
  (∃ j₀, Tendsto f.j (𝓝 x) (𝓝 j₀) ∧ ∀ y, f.q (j₀ y) = y) ∧
  ∃ c > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ᶠ n : ℕ in atTop, ∀ᶠ v in 𝓝 x,
    Realizes (N^n) γ c C f.q f.s (f.T n v)

def Fits (b n : ℕ) (v : I) (γ c C K e : ℝ) :=
  Ready b γ c C K e f.q f.s (f.j v) (f.T n v)

variable {f}

theorem Printed.initial (h : f.Printed x N γ) :
    ∃ R : ℝ, ∃ c > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ K ≥ R, ∀ᶠ n : ℕ in atTop,
      ∀ e > (0:ℝ), ∀ᶠ v in 𝓝 x, f.Fits (N^n) n v γ c C K e := by
  obtain ⟨⟨j,hj,hq⟩,c,hc,C,hC,hF⟩ := h
  refine ⟨initialCost f.q f.s j,c,hc,C,hC,fun K hk => ?_⟩
  filter_upwards [hF] with n hn e he
  exact ready hj hq hk he hn

omit [TopologicalSpace I] in
theorem Fits.change {b n : ℕ} {v : I} (h : f.Fits b n v γ c C K e)
    {c' C' : ℝ} (hc : c' ≤ c) (hC : C ≤ C') : f.Fits b n v γ c' C' K e :=
  ⟨h.cell.relax hc hC,h.read,h.write,h.initial,h.correction,h.error⟩

end Course

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end

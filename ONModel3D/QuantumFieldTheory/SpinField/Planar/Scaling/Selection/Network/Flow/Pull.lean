module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Equation
public import Mathlib.Analysis.Analytic.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Implicit

/-! Local uniqueness of the solution of a regular equation. The period matrix
can be computed in any of the table spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Filter
open scoped Topology

variable {V V₁ G D F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {o : V} {o₁ : V₁}

/-- The solution of a regular equation is locally unique. -/
theorem solution_unique (e : Chart.Equation o G D F) {s : V → D} (hs : ContinuousAt s o)
    (h₀ : s o = e.base) (h : ∀ᶠ v in 𝓝 o, e.map (s v) = e.rhs v) : s =ᶠ[𝓝 o] e.solution := by
  obtain ⟨g,_,_,hg,_⟩ := Selection.Path.Move.inverse_field e.system e.regular
  have h₁ : ∀ᶠ v in 𝓝 o, g (e.map (s v)) = s v := by
    have : Tendsto s (𝓝 o) (𝓝 e.base) := h₀ ▸ hs.tendsto
    exact this.eventually hg
  have h₂ : ∀ᶠ v in 𝓝 o, g (e.map (e.solution v)) = e.solution v := by
    have : Tendsto e.solution (𝓝 o) (𝓝 e.base) := e.at_base ▸ e.analytic.continuousAt.tendsto
    exact this.eventually hg
  filter_upwards [h,h₁,h₂,e.satisfies] with v h h₁ h₂ h₃
  rw [← h₁,← h₂,h]
  exact congrArg g h₃.symm

/-- Read the data of an equation through a restriction of the table. -/
def pull (e : Chart.Equation o₁ G D F) (R : V →L[ℝ] V₁) (h : R o = o₁) :
    Chart.Equation o G D F :=
  { e with
    rhs := e.rhs ∘ R
    data := (h.symm ▸ e.data : AnalyticAt ℝ e.rhs (R o)).comp (R.analyticAt o)
    fixed := (congrArg e.rhs h).trans e.fixed }

/-- The period matrix does not depend on the table space in which it is
computed. -/
theorem pull_period (e : Chart.Equation o₁ G D F) (R : V →L[ℝ] V₁) (h : R o = o₁) :
    (pull e R h).period =ᶠ[𝓝 o] e.period ∘ R := by
  subst h
  have hR : Tendsto R (𝓝 o) (𝓝 (R o)) := R.continuous.tendsto o
  have hs := solution_unique (pull e R rfl) (s := e.solution ∘ R)
    (e.analytic.continuousAt.comp hR) e.at_base (hR.eventually e.satisfies)
  exact hs.mono fun v hv => congrArg e.last hv.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end

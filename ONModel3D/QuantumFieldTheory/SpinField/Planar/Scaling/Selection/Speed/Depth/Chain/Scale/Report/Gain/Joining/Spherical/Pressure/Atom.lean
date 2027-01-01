module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Single

/-! Each registration is a multilinear reading of its centered
atoms. An inadmissible registration contributes zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure


open Reference Reference.Tuning Finset Translation.Vacuum
open Real (exp)
open scoped Classical Topology

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {R C L : ℝ}

namespace Layer

variable {g : Layer V}

open Fusion (Registration Exchange)
variable {h : Layer W}

namespace Combine

variable (c : Combine g h R C L)

open Fusion (Direct component)

structure Raw where
  E : Type
  [norm : NormedAddCommGroup E]
  [complex : NormedSpace ℂ E]
  v : Finset g.X → c.scalar.E → E
  unit : E
  zero : ∀ i ∈ g.S, v i 0 = 0
  analytic : ∀ i ∈ g.S, AnalyticAt ℂ (v i) 0
  register : ∀ j ∈ c.r.domain, admitted g.G g.S (c.r.label j) →
    ∃ f : ContinuousMultilinearMap ℂ (fun _ : c.r.label j => E) (c.P j),
      ∀ x, c.p j x = f (fun i => component g.G c.scalar.rank c.scalar.weight v unit i.val x)
  reject : ∀ j ∈ c.r.domain, ¬ admitted g.G g.S (c.r.label j) → ∀ z, c.p j z = 0

attribute [instance] Raw.norm Raw.complex

namespace Raw

variable {c} (b : c.Raw)

def atom := component g.G c.scalar.rank c.scalar.weight b.v b.unit

theorem vanishes (i : g.Item) (hi : i ∈ atoms g.G g.S) : b.atom i 0 = 0 := by
  have h₀ : ‖(0 : V)‖ ≤ 5*R := by
    rw [norm_zero]
    exact mul_nonneg (by norm_num) c.scalar.radius.le
  have he := c.scalar.restriction 0 h₀
  rw [map_zero,c.scalar.zero] at he
  rcases i with i|t
  · simp [atom,component,he,b.zero i (inl_mem_disjSum.mp hi)]
  simp [atom,component,he,correction,Gas.difference,Logarithm.at_zero]

theorem analytic_atom (i : g.Item) (hi : i ∈ atoms g.G g.S) :
    AnalyticAt ℂ (b.atom i) 0 := by
  have h₀ : ‖(0 : c.scalar.E)‖ ≤ 5*R := by
    rw [norm_zero]
    exact mul_nonneg (by norm_num) c.scalar.radius.le
  exact Fusion.component_analytic (c.scalar.small _ h₀)
    (fun j hj => c.scalar.analytic j hj _ h₀) c.scalar.rank b.unit b.analytic hi

end Raw

end Combine

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end

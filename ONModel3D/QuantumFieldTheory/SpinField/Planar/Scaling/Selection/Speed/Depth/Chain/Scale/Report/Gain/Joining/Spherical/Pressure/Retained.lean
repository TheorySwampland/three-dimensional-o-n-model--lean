module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Atom

/-! Remove registration labels other than single centered source
components at first order, including marked scalar components. -/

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

namespace Raw

variable {c} (b : c.Raw)
include b

theorem origin (j : c.J) (hj : j ∈ c.r.domain) : c.p j 0 = 0 := by
  by_cases ha : admitted g.G g.S (c.r.label j)
  · obtain ⟨f,hf⟩ := b.register j hj ha
    obtain ⟨i,hi⟩ := (mem_filter.mp (c.r.inside j hj)).2.1
    rw [hf]
    apply f.map_coord_zero ⟨i,hi⟩
    exact b.vanishes _ (ha.subset hi)
  exact b.reject j hj ha _

theorem derivative_zero (j : c.J) (hj : j ∈ c.r.domain)
    (hn : ¬ Direct (c.r.label j)) : HasFDerivAt (𝕜 := ℂ) (c.p j) 0 0 := by
  by_cases ha : admitted g.G g.S (c.r.label j)
  · obtain ⟨f,hf⟩ := b.register j hj ha
    rw [funext hf]
    exact Fusion.no_linear (v := b.atom) (fun i hi => b.analytic_atom i (ha.subset hi))
      (fun i hi => b.vanishes i (ha.subset hi)) f ha hn
  rw [funext (b.reject j hj ha)]
  exact hasFDerivAt_const _ _

end Raw

end Combine

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end

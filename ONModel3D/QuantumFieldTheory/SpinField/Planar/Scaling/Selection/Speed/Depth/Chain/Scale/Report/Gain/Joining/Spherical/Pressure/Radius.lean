module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Select the background radius so that all microscopic readings
lie inside a prescribed interval of positive size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure


open Reference
open scoped Topology
variable {a : Schedule} {C H t : ℝ}

theorem Prefix.working (P : Prefix a) (hc : 0 < P.C)
    (C : ℝ) (hh : 0 ≤ H) (ht : 0 < t) :
    ∃ s δ e, Response.Margin C P.C a.r (a.ρ^2) s δ e ∧
      s ≤ P.C ∧ P.C*s ≤ 1 ∧ H*s ≤ t := by
  let r := min (min a.r P.C) (min (1/P.C) (t/(H+1)))
  have hr : 0 < r := lt_min (lt_min P.radius hc)
    (lt_min (div_pos zero_lt_one hc) (div_pos ht (by positivity)))
  have hρ : 0 < a.ρ := Real.rpow_pos_of_pos (zero_lt_one.trans a.scale) _
  obtain ⟨s,δ,e,k⟩ := Response.margin C hc.le hr (pow_pos hρ 2).ne'
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp k.domain
  obtain ⟨hs,hc'⟩ := le_min_iff.mp h₁
  obtain ⟨hk,ht'⟩ := le_min_iff.mp h₂
  refine ⟨s,δ,e,{k with domain := hs},hc',?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hc).mp hk
  have hi := (le_div_iff₀ (by positivity : 0 < H+1)).mp ht'
  linarith only [hi,k.radius]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end

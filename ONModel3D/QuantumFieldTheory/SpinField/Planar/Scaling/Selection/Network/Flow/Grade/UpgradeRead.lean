module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Upgrade
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Read

/-! Read the ordinary stationary coordinates using an analytic detector
on the more expensive table at a larger width. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open Table (Map)
open Joint.Arc (Reads)

variable {κ : Type} {F : Frame κ} {o : F.Tables} {V : Family → ℝ}
    (t : Gain F o) (μ θ : Wide) (h : Real.log t.a ≤ θ.val - μ.val)
    {r : ℕ} {Z : Fin r → MvPowerSeries (Fin r) ℝ}
    {X : Family → MvPowerSeries (Fin r) ℝ}

include h in
theorem upgrade_reads (hv : Steady F.cost F.period_pos o V)
    (hD : ∃ D, AnalyticAt ℝ D (F.slice t.sheet θ.width) ∧ Joint.Arc.Reads Z t.sheet (t.raised X) θ D) :
    ∃ D, AnalyticAt ℝ D (F.slice o μ.width) ∧ Joint.Arc.Reads Z o X μ D := by
  obtain ⟨D,hd,hD⟩ := hD
  refine ⟨D ∘ t.upgrade μ θ h,hd.comp_of_eq ((t.upgrade μ θ h).analyticAt _)
    (t.upgrade_base μ θ h hv),?_⟩
  intro M x hx h₀ hs
  refine hD M (t.upgrade μ θ h ∘ x) (((t.upgrade μ θ h).analyticAt _).comp hx) ?_
    (t.upgrade_sample μ θ h hx hs)
  rw [Function.comp_apply,h₀,t.upgrade_base μ θ h hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Separate.Series

/-! The same exponential is a bounded reading at both endpoints of the angular word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory Real
open Recovery.Plane (space project vacuum)
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H} {M : VonNeumannAlgebra H}
    {c a : ℝ} {X : Field 2 → ℝ}

namespace TraceAction

theorem exponential (h : TraceAction M j c X) (ha : 0 ≤ a) :
    TraceAction M j (exp (a*c)) (fun w => exp (a*X w)) := by
  have hg : TraceAction M j (a*c) (fun w => a*X w) := by
    simpa only [abs_of_nonneg ha] using h.smul a
  refine ⟨hg.measurable.exp,fun w => ?_,?_,hg.lower.exponential hg.bound,
    hg.upper.exponential (fun w => hg.bound _)⟩
  · rw [abs_exp]
    exact exp_le_exp.mpr ((le_abs_self _).trans (hg.bound _))
  · exact fun s t hs ht hst => Real.continuous_exp.comp_aestronglyMeasurable
      (hg.inside s t hs ht hst)

end TraceAction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
end

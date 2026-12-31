module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Price
import Mathlib.Tactic.Ring

/-! Discard the late layers on a fixed smaller circle, then compare the common list of early coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Real (exp)

variable {A : Type} [MeasurableSpace A] {T : ℕ → Tilt A} {s : ℝ}

theorem Ledger.rate (h : Ledger T s) (ht : Tube T s) : CauchyRate T := by
  intro p k
  obtain ⟨B,c,d,h,hB,hc,he⟩ := h p k
  obtain ⟨R,hr,hs,h₁,h₂⟩ := cut_radius ht.positive hB hc
  refine ⟨2*(B/R^k) + earlyCost d h B,c/2,half_pos hc,?_⟩
  filter_upwards [he,eventually_ge_atTop 1,polynomial (d+d) hc]
    with m hm hpos hm' n hn l hl r hk f hf
  obtain ⟨V,hv,hv',hf⟩ := hf
  obtain ⟨x,z,hx,hz,ha⟩ := hm n hn l hl hv (by omega) n (centered n hv) hf
  have hs' : n+1 ≤ m := by omega
  have h₃ := hx.jet hB hc (ht.regular m hf) hs' hr hs h₁ h₂ hk
  have h₄ := hz.jet hB hc (ht.regular l hf) hs' hr hs h₁ h₂ hk
  have h₅ := (ha r hk).error hm' hB
  refine (abs_sub_le _ (jet x r) _).trans ((add_le_add h₃
    ((abs_sub_le _ (jet z r) _).trans (add_le_add h₅ ((abs_sub_comm ..).trans_le h₄)))).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end

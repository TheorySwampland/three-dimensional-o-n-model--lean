module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Density.Scale
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The orbit of a source under positive dilations is a level set
of the pressure. Its tangent therefore pairs to zero with the first
moment. Only the supporting plane inequality is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Density

open Critical Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Collision.Mirror (point)
open Polar (doubled)
open Ward (atField Positive)
open Strong (dilated dilated_upper)
open scoped Topology ContDiff

variable {Q : FieldLaw 2} {c Δ A s : ℝ} {F : Point 2 → ℝ}
    {X Y : Lp ℝ 2 Q.toMeasure} {φ : Mean.Functional}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}

theorem bulk_integrable (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hF : Measurable F)
    (h : Upper (3-Δ) A F) : Integrable F := by
  refine ((Sphere.weight_integrable (d := 3-Δ) (by linarith only [hΔ.2])).const_mul A).mono'
    hF.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (h.nonneg _)]
  exact h.le _

theorem Bulk.evaluate (h : Bulk hu F Y) (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hφ : Mean.Law hu X φ) (hi : Integrable F) :
    Mean.eval φ F = atField X Y := by
  obtain ⟨A,f,hf,hl⟩ := h
  exact hφ.integrate hr (fun n => (hf.window n).1) hl hi ((Sphere.weight_integrable (d := 3-Δ)
    (by linarith only [hΔ.2])).const_mul A) hf.abs hf.limit

theorem supporting (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hx : Positive hu X) (hy : Positive hu Y)
    (he : (∫ w, exp (X w) ∂Q.toMeasure) = ∫ w, exp (Y w) ∂Q.toMeasure) :
    atField X Y ≤ atField X X := by
  obtain ⟨σ,hσ,h₁⟩ := hx.tame hr
  obtain ⟨τ,hτ,h₂⟩ := hy.tame hr
  have hi := h₁.exp_mem rate_pos hσ
  have hj := h₂.exp_mem rate_pos hτ
  have h₃ := hi.integrable one_le_two
  have h₄ := hj.integrable one_le_two
  have ha := (Lp.memLp X).integrable_mul hi
  have hb := (Lp.memLp Y).integrable_mul hi
  have hle : (∫ w, Y w * exp (X w) ∂Q.toMeasure) - (∫ w, X w * exp (X w) ∂Q.toMeasure) ≤
      (∫ w, exp (Y w) ∂Q.toMeasure) - ∫ w, exp (X w) ∂Q.toMeasure := by
    erw [← integral_sub hb ha,← integral_sub h₄ h₃]
    refine integral_mono (hb.sub ha) (h₄.sub h₃) fun w => ?_
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (Y w-X w)) (exp_pos (X w)).le
    rw [← exp_add,sub_add_cancel] at hh
    change Y w * exp (X w) - X w * exp (X w) ≤ exp (Y w) - exp (X w)
    linarith only [hh]
  rw [he,sub_self,sub_nonpos] at hle
  rw [Ward.ratio,Ward.ratio]
  exact div_le_div_of_nonneg_right hle (integral_exp_pos h₃).le

theorem dilate_le (hc : Stress.ConformalLaw (Q.map fun w => c • w) Δ)
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hA : 0 ≤ A)
    (hF : ContDiff ℝ ∞ F) (h : Upper (3-Δ) A F) (he : ∀ x, F (point 0 x) = F x)
    (hx : Bulk hu F X) (hφ : Mean.Law hu X φ) (hs : 0 < s) :
    Mean.eval φ (dilated Δ s F) ≤ Mean.eval φ F := by
  have hh := dilated_upper hs (by linarith only [hΔ.2]) hA h
  obtain ⟨Y,hY⟩ := hh.reads hu hΔ
  have hs' (x : Point 2) : dilated Δ s F (point 0 x) = dilated Δ s F x := by
    have h₀ : s⁻¹ • point 0 x = point 0 (s⁻¹ • x) := by
      funext i
      by_cases hi : i = 0 <;> simp [Collision.Mirror.point_apply,hi]
    rw [dilated,h₀,he,dilated]
  have hy := double hz hΔ hh hs' hY
  have hm : Measurable (dilated Δ s F) := by
    unfold dilated
    exact measurable_const.mul (hF.continuous.measurable.comp (by fun_prop))
  rw [hy.evaluate hr hΔ hφ (bulk_integrable hΔ hm hh),
    hx.evaluate hr hΔ hφ (bulk_integrable hΔ hF.continuous.measurable h)]
  exact supporting hr hx.positive hy.positive (mass_eq hc hs hΔ hA hF h hx hy)

theorem tangent (hc : Stress.ConformalLaw (Q.map fun w => c • w) Δ)
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hA : 0 ≤ A)
    (hF : ContDiff ℝ ∞ F) (h : Upper (3-Δ) A F) (he : ∀ x, F (point 0 x) = F x)
    (hx : Bulk hu F X) (hφ : Mean.Law hu X φ) {D : ℝ}
    (hd : HasDerivAt (fun s => Mean.eval φ (dilated Δ s F)) D 1) : D = 0 := by
  have hl : IsLocalMax (fun s => Mean.eval φ (dilated Δ s F)) 1 := by
    filter_upwards [Ioi_mem_nhds one_pos] with s hs
    have h₁ : dilated Δ 1 F = F := by funext x; simp [dilated]
    rw [h₁]
    exact dilate_le hc hr hz hΔ hA hF h he hx hφ hs
  exact hd.deriv.symm.trans hl.deriv_eq_zero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Density

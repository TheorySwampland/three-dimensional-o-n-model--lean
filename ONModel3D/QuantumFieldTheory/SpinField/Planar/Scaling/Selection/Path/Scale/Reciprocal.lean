module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale.Window
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! Integrating the loss from two successive uses of the available
weight. Only the accumulated length enters the bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale.Window

open Filter Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : ℝ → E} {a r t : ℝ}

theorem reciprocal_ac (h : Window u a r t) (hv : Travel v u) :
    AbsolutelyContinuousOnInterval (gap u a r)⁻¹ 0 t := by
  let I := Icc (gap u a r t) (a * (1 + r))
  have hs : MapsTo (gap u a r) (uIcc 0 t) I := by
    rw [uIcc_of_le h.time.1]
    exact fun y hy => ⟨sub_le_sub_left (amount_mono hv hy h.time) _,
      sub_le_self _ (amount_nonneg u hy.1)⟩
  have hc : ContDiffOn ℝ 1 (Inv.inv : ℝ → ℝ) I :=
    (contDiffOn_inv ℝ).mono fun x hx => (h.room.trans_le hx.1).ne'
  obtain ⟨K, hK⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hc' : AbsolutelyContinuousOnInterval (fun _ : ℝ => a * (1 + r)) 0 t :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  have hd : AbsolutelyContinuousOnInterval (gap u a r) 0 t :=
    hc'.sub ((amount_ac hv).mono (prefix_subset h.time))
  exact hK.comp_absolutelyContinuousOnInterval hs hd

theorem reciprocal (h : Window u a r t) (hv : Travel v u) :
    IntervalIntegrable (fun y => ‖u y‖ / gap u a r y ^ 2) volume 0 t ∧
      (∫ y in (0 : ℝ)..t, ‖u y‖ / gap u a r y ^ 2) ≤ (gap u a r t)⁻¹ := by
  have hd : deriv (gap u a r)⁻¹ =ᵐ[volume.restrict (uIoc 0 t)]
      (fun y => ‖u y‖ / gap u a r y ^ 2) := by
    filter_upwards [ae_restrict_of_ae hv.integrable.norm.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_uIoc] with y hy hy'
    have hm := uIoc_subset_uIcc hy'
    have hi := hy (prefix_subset h.time hm) _ left_mem_uIcc
    rw [uIcc_of_le h.time.1] at hm
    have hgap : HasDerivAt (gap u a r) (-‖u y‖) y := hi.const_sub (a * (1 + r))
    rw [(hgap.inv (h.earlier hv hm).room.ne').deriv, neg_neg]
  have hac := h.reciprocal_ac hv
  refine ⟨hac.intervalIntegrable_deriv.congr_ae hd, ?_⟩
  rw [← intervalIntegral.integral_congr_ae_restrict hd, hac.integral_deriv_eq_sub]
  exact sub_le_self _ (inv_nonneg.mpr (h.earlier hv (left_mem_Icc.mpr h.time.1)).room.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale.Window

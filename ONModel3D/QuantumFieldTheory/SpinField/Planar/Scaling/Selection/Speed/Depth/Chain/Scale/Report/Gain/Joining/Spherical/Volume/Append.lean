module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Increase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Gap

/-! Appending a local group costs only the logarithm of the ratio between its distance and its smallest unit. No extra factor is charged to the old diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

variable {z w : Space} {r s d : ℝ}

namespace Gap

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {p : ι → Space} {a : ι → ℝ}
  {q : ι' → Space} {c : ι' → ℝ} {D : ℝ}


open Network.Volume (unitVolume unitVolume_pos)
open Network.Flow (gain_integrable gain_integral)

theorem append (ha : ∀ j, 0 < a j) (i : ι) (hi : a i ≤ d)
    (hq : ∀ j, ‖q j‖ = 1) (hd : ∀ j, dist (q j) (p i) ≤ d)
    (hs : 0 < s) (hc : ∀ j, s ≤ c j) (hsd : s ≤ d) (hdD : d ≤ D) (hD : D ≤ 1) :
    total (Sum.elim p q) (Sum.elim a c) D ≤
      total p a D + Fintype.card ι' * (16*unitVolume) * (Real.log (d/s) + 3) := by
  let K := (Fintype.card ι':ℝ)*(16*unitVolume)
  let f (r : ℝ) := min (r^3) (3*d*r^2)/r^4
  let g := (Ici s).indicator (fun r => K * f r)
  have he : Ici s ∩ Ioc 0 D = Icc s D := by
    ext r
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hs.trans_le h.1,h.2⟩⟩
  have hg : IntegrableOn g (Ioc 0 D) := by
    rw [IntegrableOn,integrable_indicator_iff measurableSet_Ici,IntegrableOn,
      Measure.restrict_restrict measurableSet_Ici,he]
    have hf : IntegrableOn f (Icc s D) :=
      by rw [integrableOn_Icc_iff_integrableOn_Ioc]; exact gain_integrable hs
    exact hf.const_mul _
  have hn : ∀ j, 0 < Sum.elim a c j := Sum.rec ha fun j => hs.trans_le (hc j)
  have hl : ∀ r ∈ Ioc 0 D, density (Sum.elim p q) (Sum.elim a c) r ≤ density p a r + g r := by
    intro r hr
    rcases lt_or_ge r s with h|h
    · have heq : cover (Sum.elim p q) (Sum.elim a c) r ⊆ cover p a r := by
        intro x hx
        obtain ⟨j,hj,hx⟩ := mem_iUnion.mp hx
        cases j with
        | inl j => exact mem_iUnion.mpr ⟨j,hj,hx⟩
        | inr j => exact (h.not_ge ((hc j).trans hj)).elim
      rw [show g r = 0 from indicator_of_notMem h.not_ge _,add_zero]
      exact div_le_div_of_nonneg_right (measureReal_mono heq) (by positivity)
    rw [show g r = K * f r from indicator_of_mem h _]
    refine (div_le_div_of_nonneg_right (mass_increase i hi hq hd c hr.1 (hr.2.trans hD))
      (by positivity : 0 ≤ r^4)).trans_eq ?_
    unfold density K f
    ring
  refine (setIntegral_mono_on (integrable hn _ D) ((integrable ha _ D).add hg)
    measurableSet_Ioc hl).trans ?_
  change ∫ r in Ioc 0 D, density p a r + g r ≤ _
  rw [integral_add (integrable ha _ D) hg]
  refine add_le_add le_rfl ?_
  rw [integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,he,
    integral_Icc_eq_integral_Ioc,integral_const_mul]
  have hv := unitVolume_pos
  exact mul_le_mul_of_nonneg_left (gain_integral (hs.trans_le hsd) hs hdD hsd) (by positivity)

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end

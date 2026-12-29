module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Shift.Tip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Left errors only see the half-disk cost beyond the initial
radius. Errors on the right are charged in the terminal coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Shift

open Set MeasureTheory Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {M K A P N c ε : ℝ}
    {H : ℝ → ℝ → ℝ} {E : ℝ → ℝ}

variable (hs : StripEntropy S M) (he : ExteriorDecay S) (hK : 0 ≤ K)
    (hh : Step.HalfBound S K) (ha : 0 < A) (h : Data S A H E)

include hs he hK hh in
theorem cap_interval {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (cap S) volume a b ∧
      (∫ x in a..b, cap S x) ≤ 2 * Erase.tail S (a/2) := by
  have hi := (cap_integrable hs he hK hh).mono_set (Ioi_subset_Ioi ha)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (hi.mono_set Ioc_subset_Ioi_self),?_⟩
  rw [intervalIntegral.integral_of_le hab,← cap_mass]
  exact setIntegral_mono_set hi (.of_forall fun _ => Erase.B_nonneg hs he _)
    (.of_forall fun _ hu => hu.1)

include hs he hK hh ha h in
theorem Data.early (hn : 10*A ≤ N) :
    IntervalIntegrable (residual H E N) volume (2*A) (N/2) ∧
      (∫ v in (2*A)..N/2, |residual H E N v|) ≤ 4 * Erase.tail S A := by
  have h₁ : 2*A ≤ N/2 := by linarith only [ha,hn]
  have h₂ : N/2 ≤ N-2*A := by linarith only [ha,hn]
  have hb : 0 ≤ 2*A := by positivity
  have hl := cap_interval hs he hK hh hb h₁
  have hr := cap_interval hs he hK hh (hb.trans h₁) h₂
  have ht : IntervalIntegrable (fun v => cap S (N-v)) volume (2*A) (N/2) := by
    simpa only [sub_sub_cancel,sub_half] using hr.1.symm.comp_sub_left N
  have he' : ∀ᵐ v ∂volume.restrict (Ioo (2*A) (N/2)),
      |E (N-v)| ≤ cap S (N-v) := by
    have hh' := (volume.measurePreserving_sub_left N).quasiMeasurePreserving.ae
      ((ae_restrict_iff' measurableSet_Ioi).mp (h.limit_le ha))
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hh'] with x hx hx'
    exact hx (show N-x ∈ Ioi 0 by
      apply sub_pos.mpr
      linarith only [hx'.2,hn,ha])
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le h₁).mp (hl.1.add ht)
  have hmeas := ((h.measurable N).sub (h.em.comp ((measurable_const (a := N)).sub measurable_id')))
  have hu : ∀ᵐ v ∂volume.restrict (Ioo (2*A) (N/2)),
      |residual H E N v| ≤ cap S v + cap S (N-v) := by
    filter_upwards [he',ae_restrict_mem measurableSet_Ioo] with v hv hv'
    have hx := h.bound _ _ hn (show v ∈ Ioo (2*A) N from
      ⟨hv'.1,by linarith only [hv'.2,ha,hn]⟩)
    rw [min_eq_left (by linarith only [hv'.2] : v ≤ N-v)] at hx
    exact (abs_sub _ _).trans (add_le_add hx hv)
  have hj : IntegrableOn (residual H E N) (Ioo (2*A) (N/2)) :=
    hi.mono' hmeas.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hu)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le h₁).mpr hj,?_⟩
  have hev := intervalIntegral.integral_comp_sub_left (a := 2*A) (b := N/2) (cap S) N
  rw [sub_half] at hev
  have h₃ : (∫ x in N/2..(N-2*A), cap S x) ≤ 2*Erase.tail S A := by
    have hm := cap_interval hs he hK hh hb (h₁.trans h₂)
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hm
    exact (intervalIntegral.integral_mono_interval h₁ h₂ le_rfl
      (.of_forall fun _ => Erase.B_nonneg hs he _) hm.1).trans hm.2
  have h₄ := hl.2
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h₄
  have h₅ := integral_mono_ae hj.abs hi hu
  simp only [setIntegral_congr_set Ioo_ae_eq_Ioc] at h₅
  rw [← intervalIntegral.integral_of_le h₁,
    ← intervalIntegral.integral_of_le h₁,intervalIntegral.integral_add hl.1 ht,hev] at h₅
  linarith only [h₅,h₃,h₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Shift
end

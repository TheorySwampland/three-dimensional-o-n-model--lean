module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Choice.Patch
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Collision.Approx

/-! Choose a sequence of windows with unit mass and a uniform positive
response. The centers have a common compact set, and every normalized
window remains supported in the original closed support. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical Collision Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

theorem choose_small {L : RealTest → ℂ}
    (hadd : ∀ f g, Window f → Window g → L (f+g) = L f + L g)
    (hsm : ∀ c : ℝ, 0 ≤ c → ∀ f, Window f → L (c • f) = (c : ℂ) * L f)
    {F : RealTest} (hf : Window F) (hne : L F ≠ 0) :
    ∃ x ∈ tsupport ⇑F, ∃ (f : ℕ → RealTest) (c : ℝ), Concentrates f x ∧ 0 < c ∧
      (∀ n, c ≤ ‖L (f n)‖) ∧ ∀ n, tsupport ⇑(f n) ⊆ tsupport ⇑F := by
  have hm : 0 < ∫ v, F v := by
    by_cases hz : ∀ v, F v = 0
    · have hzero : L 0 = 0 := by simpa using hsm 0 le_rfl F hf
      exact (hne ((congrArg L (SchwartzMap.ext hz)).trans hzero)).elim
    obtain ⟨v,hv⟩ := not_forall.mp hz
    exact integral_pos_of_integrable_nonneg_ne_zero F.continuous F.integrable hf.2 hv
  let c := ‖L F‖ / 2 / (∫ v, F v)
  have hc : 0 < c := div_pos (half_pos (norm_pos_iff.mpr hne)) hm
  have hl : c * (∫ v, F v) < ‖L F‖ := by
    unfold c
    rw [div_mul_cancel₀ _ hm.ne']
    exact half_lt_self (norm_pos_iff.mpr hne)
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose w p hw hp hb hs using fun n =>
    choose_patch hadd hsm hf hl (show 0 < r n by unfold r; positivity)
  obtain ⟨x,hx,k,hk,ht⟩ := (show IsCompact (tsupport ⇑F) from hf.1).tendsto_subseq hw
  exact ⟨x,hx,p ∘ k,c,
    Spot.concentrates_of_moving_bumps ht (hr.comp hk.tendsto_atTop) (fun n => hp (k n)),
    hc,fun n => hb (k n),fun n => hs (k n)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

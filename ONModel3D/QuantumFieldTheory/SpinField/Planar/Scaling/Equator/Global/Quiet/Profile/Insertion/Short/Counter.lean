module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Short.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Count changes can be summed from a fixed reference hole without
dividing by the normalization rate. Use any fixed positive upper
bound on that rate as the summation power. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real Set
open QFTInfra.Foundation (Point)

variable {F : Frame} {T : Rate F.ν} {C a r x b c p : ℝ}

theorem Chain.correction (h : F.Chain T C a r x b c) (hb : 0 < b)
    (hc : b ≤ c) (hc' : c ≤ 1) (hp : 0 < p) (hr : r ≤ p)
    (z : Site) (ω : Point 2 → ℝ) :
    |F.correction b z ω - F.correction c z ω| ≤
      (T.trace C * a + T.noise C * exp (-x)) * dyadicCost p * b^(-p) := by
  let G (s : ℝ) := F.correction s⁻¹ z ω
  let K := T.trace C * a + T.noise C * exp (-x)
  have hc₀ := hb.trans_le hc
  have h₀ := h b ⟨le_rfl,hc⟩ b ⟨le_rfl,by linarith only [hb]⟩
  have h₁ := T.E.positive
  have h₂ := Count.volumeCost_pos
  have h₃ := h₀.cost
  have h₄ := h₀.size
  have h₅ : 0 ≤ T.trace C * a := by unfold Rate.trace; positivity
  have h₆ : 0 ≤ T.noise C * exp (-x) := by unfold Rate.noise; positivity
  have hh : |G c⁻¹ - G b⁻¹| ≤ K * dyadicCost p * (b⁻¹)^p := by
    refine dyadic (inv_pos.mpr hc₀) (inv_anti₀ hb hc) hp (add_nonneg h₅ h₆) G ?_
    intro u v hu huv hv hvu
    have hu' := (inv_pos.mpr hc₀).trans_le hu
    have hv' := hu'.trans_le huv
    have hy : b ≤ v⁻¹ := (inv_inv b).symm.le.trans (inv_anti₀ hv' hv)
    have hz : u⁻¹ ≤ c := (inv_anti₀ (inv_pos.mpr hc₀) hu).trans_eq (inv_inv c)
    have hl : u⁻¹ ≤ 2*v⁻¹ := by
      rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ hu' hv',one_mul]
      exact hvu
    have hm := inv_anti₀ hu' huv
    have hk := h _ ⟨hy,hm.trans hz⟩ _ ⟨hm,hl⟩
    have ht : 1 ≤ v := ((one_le_inv₀ hc₀).mpr hc').trans (hu.trans huv)
    unfold G
    rw [abs_sub_comm,correction_sub,add_mul]
    refine hk.difference.trans (add_le_add ?_ (le_mul_of_one_le_right h₆ (one_le_rpow ht hp.le)))
    rw [rpow_neg (inv_pos.mpr hv').le,inv_rpow hv'.le,inv_inv]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ht hr) h₅
  unfold G K at hh
  rw [inv_inv,inv_inv,abs_sub_comm,inv_rpow hb.le,← rpow_neg hb.le] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

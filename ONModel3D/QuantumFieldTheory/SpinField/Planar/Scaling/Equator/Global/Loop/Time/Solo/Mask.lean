module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Weighted.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounds for the angular mask and its weighted signal -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Mask

open MeasureTheory Real Set Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {M C p ε θ : ℝ}

theorem bounds (hC : 0 ≤ C) (hp : 0 < p) (he : ε ∈ Ioc (0:ℝ) 1)
    (hc : C*(p+ε^(1/12:ℝ)) ≤ 1/2) (ht : 0 < θ) :
    q p 1 θ/2 ≤ mask C p ε θ ∧ mask C p ε θ ≤ 1 ∧ 1 - mask C p ε θ ≤ ε/θ := by
  have he₀ := he.1
  have hn : 0 ≤ C*(p+ε^(1/12:ℝ)) := by positivity
  have ht' : 0 ≤ cap p ε θ := by unfold cap q; positivity
  have hq : q p 1 θ ≤ q p ε θ := by
    refine min_le_min (rpow_le_rpow (by positivity) ?_ hp.le) le_rfl
    exact div_le_div_of_nonneg_left ht.le he₀ he.2
  have hv := mul_le_mul hc (show cap p ε θ ≤ q p ε θ from min_le_left ..) ht' (by norm_num)
  have hq₁ : 0 ≤ q p 1 θ := by unfold q; positivity
  have hq₂ : q p ε θ ≤ 1 := min_le_right ..
  have hb : q p 1 θ/2 ≤ mask C p ε θ := by unfold mask; linarith only [hq,hv]
  refine ⟨hb,(sub_le_self _ (mul_nonneg hn ht')).trans hq₂,?_⟩
  rcases le_total θ ε with h|h
  · exact (sub_le_self _ ((div_nonneg hq₁ two_pos.le).trans hb)).trans ((one_le_div ht).mpr h)
  have hu : q p ε θ = 1 := min_eq_right (one_le_rpow ((one_le_div he₀).mpr h) hp.le)
  rw [mask,hu,sub_sub_cancel]
  exact (mul_le_of_le_one_left ht' (hc.trans (by norm_num))).trans (min_le_right ..)

theorem expand (hs : StripEntropy S M) (C : ℝ) (he : 0 < ε) (p t : ℝ) :
    signal S (mask C p ε) t =
      signal S (q p ε) t - C*(p+ε^(1/12:ℝ))*signal S (cap p ε) t := by
  have hq := Profile.integrable hs (q_measurable measurable_const measurable_const measurable_id)
    (fun _ => q_bound p he) t
  have hb := Profile.integrable hs (cap_measurable measurable_const measurable_const measurable_id)
    (fun _ => cap_bound p he) t
  simp only [signal,mask,sub_mul,mul_assoc (C * _) (cap p ε _) _]
  simp only [id_eq] at hq hb
  rw [integral_sub hq (hb.const_mul (C*(p+ε^(1/12:ℝ)))),integral_const_mul]

theorem lower (hs : StripEntropy S M) (hC : 0 ≤ C) (hp : 0 < p) (he : ε ∈ Ioc (0:ℝ) 1)
    (hc : C*(p+ε^(1/12:ℝ)) ≤ 1/2) (t : ℝ) :
    1/2*signal S (q p 1) t ≤ signal S (mask C p ε) t := by
  have hn := Profile.nonneg (S := S) (f := fun θ => mask C p ε θ - 1/2*q p 1 θ)
    hs (fun θ hθ => sub_nonneg.mpr (by linarith only [(bounds hC hp he hc hθ.1).1])) t
  have hi := Profile.integrable hs (q_measurable measurable_const measurable_const measurable_id)
    (fun _ => q_bound p one_pos) t
  have hm : Measurable (mask C p ε) :=
    (q_measurable measurable_const measurable_const measurable_id).sub
      ((cap_measurable measurable_const measurable_const measurable_id).const_mul _)
  have hm' := Profile.integrable hs hm (B := 1) (fun θ hθ => by
    have hp₀ : 0 ≤ q p 1 θ := by have := hθ.1; unfold q; positivity
    obtain ⟨h₁,h₂,_⟩ := bounds hC hp he hc hθ.1
    rw [abs_of_nonneg ((div_nonneg hp₀ two_pos.le).trans h₁)]
    exact h₂) t
  simp only [signal,sub_mul,mul_assoc (1/2:ℝ)] at hn
  simp only [id_eq] at hi
  rw [integral_sub hm' (hi.const_mul (1/2:ℝ)),integral_const_mul] at hn
  exact sub_nonneg.mp hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Mask
end

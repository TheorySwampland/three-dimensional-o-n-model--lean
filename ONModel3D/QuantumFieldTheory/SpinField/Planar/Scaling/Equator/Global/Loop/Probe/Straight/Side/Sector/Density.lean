module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Sector.Weight
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A folded straight-arm contribution bounds every finite cap drop off the two tips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Sector

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Sweep.Inner
open UniqueCFT.Selection UniqueCFT.Selection.WingMotion

variable {S : Finset Sweep.Site → ℝ} {M β b θ m t : ℝ}



def halfTerm (S : Finset Sweep.Site → ℝ) (β t : ℝ) :=
  (Ioc 0 (π/2)).indicator (fun θ => farCharge (1/128) β 1 θ *
    fullProfile S (exp t) θ)

def armTerm (S : Finset Sweep.Site → ℝ) (β t θ : ℝ) :=
  β⁻¹ * (halfTerm S β t θ + halfTerm S β t (π-θ))

theorem halfTerm_nonneg (hs : StripEntropy S M) (hβ : 0 < β) (t θ : ℝ) : 0 ≤ halfTerm S β t θ := by
  by_cases h : θ ∈ Ioc (0:ℝ) (π/2)
  · rw [halfTerm,indicator_of_mem h]
    exact mul_nonneg (farCharge.nonneg _ hβ h.1 zero_le_one)
      (mul_nonneg zero_le_two (charge_nonneg hs (exp_pos _)
        ⟨h.1,h.2.trans_lt (half_lt_self pi_pos)⟩))
  rw [halfTerm,indicator_of_notMem h]

theorem halfTerm_integrable (hs : StripEntropy S M) (hβ : 0 < β) (t : ℝ) : Integrable (halfTerm S β t) := by
  rw [halfTerm,integrable_indicator_iff measurableSet_Ioc]
  exact far_weight_integrable hs (by norm_num) hβ t

theorem halfTerm_mass (S : Finset Sweep.Site → ℝ) (β t : ℝ) :
    (∫ θ, halfTerm S β t θ) = farLog S (1/128) β t := by
  rw [halfTerm, integral_indicator measurableSet_Ioc, integral_Ioc_eq_integral_Ioo, farLog]

theorem armTerm_nonneg (hs : StripEntropy S M) (hβ : 0 < β) (t θ : ℝ) : 0 ≤ armTerm S β t θ :=
  mul_nonneg (inv_nonneg.mpr hβ.le)
    (add_nonneg (halfTerm_nonneg hs hβ t _) (halfTerm_nonneg hs hβ t _))

theorem armTerm_integrable (hs : StripEntropy S M) (hβ : 0 < β) (t : ℝ) : Integrable (armTerm S β t) := by
  have hi := halfTerm_integrable hs hβ t
  have hj := (volume.measurePreserving_sub_left π).integrable_comp_of_integrable hi
  exact Integrable.const_mul (Integrable.add hi hj) _

theorem armTerm_mass (hs : StripEntropy S M) (hβ : 0 < β) (t : ℝ) :
    (∫ θ, armTerm S β t θ) = 2 / β * farLog S (1/128) β t := by
  have hi := halfTerm_integrable hs hβ t
  have hj : Integrable (fun θ => halfTerm S β t (π-θ)) :=
    (volume.measurePreserving_sub_left π).integrable_comp_of_integrable hi
  unfold armTerm
  rw [integral_const_mul, integral_add hi hj, integral_sub_left_eq_self,halfTerm_mass]
  ring

theorem halfTerm_covers (hs : StripEntropy S M) (hβ : 0 < β) (hm : 0 ≤ m) (hθ : θ ∈ Icc (β/128) (π/2))
    (t : ℝ) :
    (exp t)^2 * capDrop S (exp t) m θ ≤ β⁻¹ * halfTerm S β t θ := by
  have hh : θ ∈ Ioc 0 (π/2) := ⟨by linarith only [hβ,hθ.1],hθ.2⟩
  have ht : θ ∈ Ioo 0 π := ⟨hh.1,hh.2.trans_lt (half_lt_self pi_pos)⟩
  have hu := (farCharge.region (θ := θ) hβ (by norm_num : (0:ℝ) < 1/128)
    (show (1:ℝ) ≤ 1 by exact le_rfl)).mpr (by linarith only [hθ.1])
  have hc := charge_le hs (exp_pos t) hm ht
  have hsin : θ ≤ 2 * sin θ := by
    have h₁ : 1/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith only [pi_lt_four])
    linarith only [mul_le_mul_of_nonneg_right h₁ hh.1.le,mul_le_sin hh.1.le hh.2]
  have hd := mul_nonneg (sq_nonneg (exp t)) (capDrop_nonneg hs.submod
    hs.site (exp_pos t) hm ht)
  rw [halfTerm,indicator_of_mem hh,farCharge,ite_eq_left hu,mul_one,← mul_assoc,
    ← mul_div_assoc,inv_mul_cancel₀ hβ.ne',one_div,le_inv_mul_iff₀ hh.1,fullProfile]
  linarith only [hc,mul_le_mul_of_nonneg_right hsin hd]

theorem armTerm_covers (hs : StripEntropy S M) (hf : FlipInvariant S) (hβ : 0 < β) (hm : 0 ≤ m)
    (hθ : θ ∈ Icc (β/128) (π - β/128)) (t : ℝ) :
    (exp t)^2 * capDrop S (exp t) m θ ≤ armTerm S β t θ := by
  rw [armTerm,mul_add]
  rcases le_total θ (π/2) with ha|ha
  · exact (halfTerm_covers hs hβ hm ⟨hθ.1,ha⟩ t).trans
      (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hβ.le) (halfTerm_nonneg hs hβ _ _)))
  rw [← capDrop_reflect hf]
  exact (halfTerm_covers hs hβ hm
    ⟨by linarith only [hθ.2],by linarith only [ha]⟩ t).trans
      (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hβ.le) (halfTerm_nonneg hs hβ _ _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Sector
end

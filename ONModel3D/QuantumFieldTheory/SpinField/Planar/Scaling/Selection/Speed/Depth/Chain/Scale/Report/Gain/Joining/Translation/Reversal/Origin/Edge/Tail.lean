module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Outside a block of nearest-site cells the sixth-power density has an inverse-cubic integral bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open MeasureTheory Filter
open Network.Volume (Space)
open scoped Classical Topology
namespace Far

variable {L K r : ℝ} {X : Finset Site} {n : ℕ} {z : Space}


open Acceleration.Start.Local (region site site_near region_measurable)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)

theorem beyond (hr : 0 < r) (hn : 1 ≤ n) (hX : box n ⊆ X)
    (hz : z ∈ (region r X)ᶜ) : r * n / 2 ≤ ‖z‖ := by
  have h₁ : (n:ℝ) < ‖site r z‖ := by
    exact lt_of_not_ge fun h => hz (hX (Critical.mem_box_norm.mpr h))
  have h₂ : ‖WithLp.ofLp z‖ ≤ ‖z‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun j => PiLp.norm_apply_le z j
  have h₃ := norm_sub_norm_le (r • embed (site r z)) (WithLp.ofLp z)
  rw [norm_smul_of_nonneg hr.le,embed_norm,norm_sub_rev] at h₃
  have h₄ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_left h₄ hr.le, mul_lt_mul_of_pos_left h₁ hr,
    h₂,h₃,site_near hr z]

theorem estimate {U : Set Space} (hL : 0 < L) (hK : 0 ≤ K)
    {f : Space → ℝ} (hz : ∀ᵐ z ∂volume.restrict U, L ≤ ‖z‖)
    (hf : ∀ᵐ z ∂volume.restrict U, ‖f z‖ ≤ K * (‖z‖⁻¹)^6) :
    ‖∫ z in U, f z‖ ≤ K * mass * (L⁻¹)^3 := by
  have hg := (weight_finite.comp_smul (inv_ne_zero hL.ne')).const_mul (K * (64 * (L⁻¹)^6))
  refine (norm_integral_le_of_norm_le (hg.integrableOn (s := U)) ?_).trans ?_
  · filter_upwards [hz,hf] with z hx hy
    exact hy.trans ((mul_le_mul_of_nonneg_left (weight_scale hL hx) hK).trans_eq
      (mul_assoc _ _ _).symm)
  · refine (setIntegral_le_integral hg ?_).trans_eq (weight_integral hL K)
    exact Eventually.of_forall fun z => mul_nonneg (by positivity) (weight_nonneg _)

theorem tail (hr : 0 < r) (hn : 1 ≤ n) (hX : box n ⊆ X) (hK : 0 ≤ K)
    {f : Space → ℝ} (hf : ∀ᵐ z ∂volume.restrict (region r X)ᶜ, ‖f z‖ ≤ K * (‖z‖⁻¹)^6) :
    ‖∫ z in (region r X)ᶜ, f z‖ ≤ K * mass * ((r * n / 2)⁻¹)^3 := by
  have h : 0 < n := hn
  refine estimate (by positivity) hK ?_ hf
  filter_upwards [ae_restrict_mem (region_measurable r X).compl] with z hz
  exact beyond hr hn hX hz

end Far

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end

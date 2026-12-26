module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Prism
import Mathlib.Tactic

/-! The angular cost of removing the field is determined by the mean radius at its two endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory Filter
open scoped Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
  (fieldLaw fieldFactor)
open FixedCenter.Large (prismMap)

variable {N L : ℕ+} {β ρ m : ℝ} {r : ℕ} [NeZero r]

theorem orientation_le {K t : ℝ} (hρ : 0 < ρ) (hm : 0 < m) (ht : 0 ≤ t)
    (h₀ : radialError (Periodic.law N L β (r * L.val)) m ≤ K / L.val)
    (h₁ : errorAt N L β ρ m r t ≤ K / L.val) :
    |logAt N L β ρ m r t - Real.log (Z N L β r) -
      Real.log (Phi N (signal L ρ r t))| ≤ (ρ * r * K / m^2) * t := by
  have hl := width_pos L
  have hf : 0 ≤ field L ρ m t := by unfold field; positivity
  rw [logAt, add_sub_cancel_left, ← signal_eq L ρ hm r t]
  refine (factor_error N β (prismMap (r * L.val) L.val) (field L ρ m t) hm).trans
    ((mul_le_mul_of_nonneg_left (max_le h₀ h₁) (by positivity)).trans_eq ?_)
  rw [abs_of_nonneg (by positivity), card_period, field]
  field_simp

theorem Endpoint.limit {t : ℕ+ → ℝ} (h : Endpoint N β ρ m r t)
    (hρ : 0 < ρ) (hm : 0 < m) (ht : Tendsto t widths (𝓝[>] 0)) :
    Tendsto (fun L => logAt N L β ρ m r (t L) - Real.log (Z N L β r) -
      Real.log (Phi N (signal L ρ r (t L)))) widths (𝓝 0) := by
  obtain ⟨K,_,hK⟩ := h
  have hu := (tendsto_nhdsWithin_iff.mp ht).1.const_mul (ρ * r * K / m^2)
  rw [mul_zero] at hu
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ?_ hu)
  filter_upwards [hK, ht.eventually self_mem_nhdsWithin] with L hL hp
  rw [sub_zero, Real.norm_eq_abs]
  exact orientation_le hρ hm (le_of_lt hp) hL.1 hL.2

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end

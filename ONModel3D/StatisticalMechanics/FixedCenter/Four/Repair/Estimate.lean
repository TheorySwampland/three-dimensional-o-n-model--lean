module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Repair.Integral
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Repair.Hit
import Mathlib.Tactic

/-! Integrate the pointwise loss after a common scalar weighting.
The marked set enters only through its expected cardinality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Repair

open MeasureTheory Finset
open Four.Stream
open Leaf (Side)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
  {G : Graph N V E} {m : ℕ} {Δ C K R τ a : ℝ} {t : E → ℝ}

theorem scaled (h : Resample.Valid G t m Δ C R) (hd : Fill.Degree G)
    (hr : ∀ e, Radial.Control G t m Δ e) (hm : (m:ℝ)*Δ ≤ Buffer.threshold G.β)
    (j : Fin m) (hT : ∀ᵐ z ∂Resample.joint G t m Δ C K R, ∀ i : Side E,
      Damage.radius G (Polar.time Δ j) i (now (Reload.out G z) (j.val+1)) ∈ Set.Icc (1/2:ℝ) 2)
    (ha : 0 ≤ a) :
    a * (Tilted.gain G t - ∫ ω, reading G t Δ j ω ∂Resample.law G t m Δ C K R) ≤
      Damage.scale C (Polar.time Δ j) * (a ^ 2 * (Fintype.card (Side E) * moment N G.β) +
        24 * ∫ z, Reload.count z ∂Resample.joint G t m Δ C K R) := by
  have hs := Convert.time_pos h.size j
  have hp : ∀ᵐ z ∂Resample.joint G t m Δ C K R,
      a * (reading G t Δ j z.1 - reading G t Δ j (Reload.out G z)) ≤
      Damage.scale C (Polar.time Δ j) * (a ^ 2 * energy G t Δ j z + 24 * Reload.count z) := by
    filter_upwards [Fresh.positive h K, h.joined K, hT] with z hy hg htz
    exact (mul_le_mul_of_nonneg_left
      (Damage.comparison_interval G t z.2.1 hs (j.val+1) z.1 z.2.2 hy hg htz) ha).trans
      (bill_le hd t Δ C a j z)
  obtain ⟨hb,eb⟩ := before h K j
  obtain ⟨ho,eo⟩ := after h hd K j
  obtain ⟨he,ee⟩ := energy_bound h K hr hm j
  have hc := h.integrable_count K
  have hv := integral_mono_ae ((hb.sub ho).const_mul a)
    (((he.const_mul (a ^ 2)).fun_add (hc.const_mul 24)).const_mul _) hp
  simp only [Pi.sub_apply] at hv
  rw [integral_const_mul, integral_sub hb ho, eo, integral_const_mul,
    integral_add (he.const_mul _) (hc.const_mul _), integral_const_mul, integral_const_mul] at hv
  refine (mul_le_mul_of_nonneg_left (sub_le_sub eb le_rfl) ha).trans (hv.trans ?_)
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ee (sq_nonneg _)) le_rfl)
    (scale_nonneg _ _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Repair
end

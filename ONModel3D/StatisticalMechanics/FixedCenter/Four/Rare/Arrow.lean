module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rare.Alarm
import Mathlib.Tactic

/-! An arrow-count tail under the posterior has old density divided by the
tilt. The tilt cancels when integrating against its probability law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rare

open MeasureTheory Finset Filter Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Topology

variable {N : ℕ+} {V E : Type} {m : ℕ} {β Δ b C K R d : ℝ}
  {ω : World N V E m} {e : E}

variable [Fintype V] [Fintype E] {G : Graph N V E} {t : E → ℝ}

theorem hasSum_excess (G : Graph N V E) (t : E → ℝ) (i : Side E)
    (hΔ : 0 < Δ) (K : ℝ) (ω : World N V E m) :
    HasSum (fun n => Resample.arrow G t Δ ω n * count K n i) (excess G t Δ K i ω) := by
  refine ((Old.hasSum_tail G t i hΔ K ω).div_const (Tilted.weight G t Δ ω)).congr_fun ?_
  intro n
  rw [Resample.arrow,div_mul_eq_mul_div]
  rfl

theorem reject_le (G : Graph N V E) (t : E → ℝ) (hΔ : 0 < Δ) (hC : 0 ≤ C)
    (hR : 0 < R) (K : ℝ) (e : E) (ω : World N V E m) :
    Resample.reject G t Δ C K R e ω ≤
      alarm C R e ω + ∑ p : Bool, excess G t Δ K (e,p) ω := by
  have ha := (Resample.hasSum_arrow G t hΔ ω).mul_right (alarm C R e ω)
  rw [one_mul] at ha
  have hb := hasSum_sum (s := univ) (fun p _ => hasSum_excess G t (e,p) hΔ K ω)
  refine hasSum_le (fun n => ?_) (Resample.hasSum_reject G t C K R hΔ e ω) (ha.add hb)
  rw [← mul_sum,← mul_add]
  exact mul_le_mul_of_nonneg_left (keep_le hC hR K e ω n) (Resample.arrow_nonneg G t hΔ ω n)

theorem excess_cancel (G : Graph N V E) (t : E → ℝ) (i : Side E)
    (hΔ : 0 < Δ) (K : ℝ) (ω : World N V E m) :
    Tilted.weight G t Δ ω * excess G t Δ K i ω = Old.tail G t i Δ K ω :=
  mul_div_cancel₀ _ (Tilted.weight_pos G t hΔ ω).ne'

theorem excess_le (i : Side E) (hr : Radial.Control G t m Δ i.1)
    (hm : (m:ℝ)*Δ ≤ Buffer.threshold G.β) (K : ℝ) :
    Integrable (excess G t Δ K i) (Tilted.law G t m Δ) ∧
      (∫ ω, excess G t Δ K i ω ∂Tilted.law G t m Δ) ≤ Old.D G.β * Real.exp (-K) := by
  obtain ⟨hi,hu⟩ := Old.tail_bound G t i hr hm K
  constructor
  · rw [Tilted.integrable G t hr.size]
    simp only [Tilted.density,div_mul_eq_mul_div,excess_cancel G t i hr.size]
    exact hi.div_const _
  rw [Tilted.integral_div G t hr.size, div_le_iff₀ (Tilted.mass_pos G t)]
  simp only [excess_cancel G t i hr.size]
  exact hu.trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rare
end

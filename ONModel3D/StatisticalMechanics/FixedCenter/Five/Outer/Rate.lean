module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer.Cost

/-! The two pressure exponents give simultaneous first- and second-cost bounds on a finite graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer

open MeasureTheory LeeYang PhaseDiagram Finset
open LayerBridge.Capacity (exchange continuous_exchange)
open Large.Plane (localRatio)
open Moderate (planar)
open Moderate.Coupling (Distinct shareWeight shareMean tilted)
open Moderate.Exchange (tableGain tableRatio)
open Split
open scoped unitInterval

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]

namespace Table

variable (P : Table N V E) {f g : (V → ℝ) → (V → ℝ) → ℝ}


open Five.Path (gap radial)

structure Test (C t : ℝ) : Prop where
  pos : 0 < C
  first : P.pressure (P.test gap (weak t)) ≤ C * weak t ^ r * Fintype.card V
  next : P.pressure (P.test gap (strong t)) ≤ C * strong t ^ r * Fintype.card V
  last : P.pressure (P.test radial (fourth t)) ≤ C * fourth t ^ (4*r/(2+r)) * Fintype.card V

variable {P} [DecidableEq V] {D t C : ℝ}
variable (h : P.Test C t) (hn : Network P.u P.v P.J D) (ht : 0 < t) (ht' : t ≤ 1)
  (hs : ∀ e, |P.s e| ≤ t)
include h hn ht ht' hs

theorem Test.displacement :
    (∫ η, P.displacement (P.total η) ∂P.γ) ≤ (C+2*D)*t^(0.3527:ℝ)*Fintype.card V := by
  have hc := h.pos
  have hd := hn.nonneg
  have hw := h.first
  rw [weak_power ht] at hw
  apply le_of_mul_le_mul_left _ (weak_pos ht)
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (weak_scale ht ht') (by positivity : 0 ≤ C+2*D))
    (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
  linarith only [hm,hw,P.displacement_le hn ht' hs (weak t)]

theorem Test.harmonic :
    4096 * (∫ η, P.harmonic (strong t) (P.total η) ∂P.γ) / threshold t ^ 2 ≤
      4096 * (2*C+2*D)*t^(0.4476:ℝ)*Fintype.card V := by
  have hc := h.pos
  have hd := hn.nonneg
  have hw := h.last
  rw [fourth_power ht] at hw
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (strong_square ht ht') hd)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
  have h₃ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (fourth_scale ht ht') (by positivity : 0 ≤ 2*C+2*D))
    (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
  rw [div_le_iff₀ (sq_pos_of_pos (threshold_pos ht))]
  apply le_of_mul_le_mul_left _ (fourth_pos ht)
  linarith only [h₂,h₃,h.next,hw,P.harmonic_le hn ht' hs (strong t) (fourth t)]

theorem Test.second :
    (∫ η, P.second D t (P.total η) ∂P.γ) ≤
      (4*D+4096*(2*C+2*D)+2*(C+2*D))*t^(0.4476:ℝ)*Fintype.card V := by
  have hh := mul_le_mul_of_nonneg_left (h.displacement hn ht ht' hs) (threshold_pos ht).le
  have he : D*t^2*Fintype.card V / strong t = D*t^(0.4476:ℝ)*Fintype.card V := by
    rw [strong_scale ht,div_eq_iff (strong_pos ht).ne']
    ring
  rw [P.second_integral,he]
  rw [← mul_assoc,mul_left_comm (threshold t) (C+2*D),threshold_scale ht] at hh
  linarith only [h.harmonic hn ht ht' hs,hh]

end Table

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer
end

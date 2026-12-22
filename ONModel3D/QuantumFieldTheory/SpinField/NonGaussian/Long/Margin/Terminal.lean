module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin.Result

/-! Read both nonnegative losses from the very same terminal radii as the height experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin

open Filter MeasureTheory Threshold Bridge
open Bridge.Prediction (observedSites mem_observedSites region mem_region)
open Bridge.Chain (flat mag probe damage family)
open Bridge.Chain.Projection (shortage)
open Relative (points duration duration_pos)
open Relative.Probe (frame frame_span lifted_points frame_outside frame_inside points_in points_total)
open Critical (Spacing)
open StatisticalMechanics.PhaseDiagram (spinTwoPoint)
open StatisticalMechanics.PhaseDiagram.XY (freeState freeLaw)
open scoped Topology ENNReal Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Spacing → SpinConfiguration 2 → Field 2} {Λ : Finset Site}
    {q : ↥Λ → ℝ} {D Y : Finset ↥Λ} {a b : ↥Λ} {o z x y : Site}
    {i j d k n L R : ℕ} {ρ c C γ : ℝ}
local notation "G" => freeGraph betaChi_pos.le Λ

open Bridge.Prediction (Shrink)
open Critical (slidingConstant slidingConstant_pos pointDecayConstant pointDecayConstant_pos)
open Height.Local (outerRecord Intact)
variable {B m : ℕ}
local notation "D₀" => observedSites Λ (frame o i)

def fine (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ)
    (Λ : Finset Site) (o : Site) (i : ℕ) (r : ↥Λ → ℝ) :=
  let S := observedSites Λ (frame o i)
  ENNReal.ofReal (damage (freeGraph betaChi_pos.le Λ) S S (duration ν ρ i) r)

theorem measurable_fine : Measurable (fine ν ρ Λ o i) :=
  (Chain.continuous_damage ..).measurable.ennreal_ofReal

theorem total_fine (hν : IsFreeBoundaryState betaChi ν)
    (hq : 0 ≤ q) (hQ : q ≤ 1) (a : ↥Λ) :
    (∑ b ∈ D₀, Marked.total G q a b (fine ν ρ Λ o i)) =
      ENNReal.ofReal (Chain.outer G q a D₀ (damage G D₀ D₀ (duration ν ρ i))) := by
  have hn (b) : ∀ᵐ t ∂Marked.law G q a b,
      0 ≤ damage G D₀ D₀ (duration ν ρ i) (t 0) :=
    (Marked.law_bound G a b hq).mono fun _ ht =>
      Chain.damage_nonneg G ht.1 (ht.2.trans hQ) (duration_pos hν ρ i) _ _
  have hs (b) : 0 ≤ Chain.see G q a b (damage G D₀ D₀ (duration ν ρ i)) :=
    integral_nonneg_of_ae (hn b)
  rw [Chain.outer,ENNReal.ofReal_sum_of_nonneg (fun b _ => hs b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Marked.law_total _ _ _ _ measurable_fine, Chain.see,
    ofReal_integral_eq_lintegral_ofReal (Chain.integrable_end G hq a b
      (Chain.continuous_damage ..)) (hn b)]
  rfl

theorem Estimate.pay (h : Estimate ν ρ γ C d i o Λ)
    (hν : IsFreeBoundaryState betaChi ν) (hq : Intact q o (2^d*2^i)) (a : ↥Λ) :
    (∑ b ∈ D₀, Marked.total G q a b (fine ν ρ Λ o i)) ≤
      ENNReal.ofReal (C*(2:ℝ)^(-γ*d)*bulk ν i) *
      ∑ b ∈ D₀, ENNReal.ofReal (response G q a b) := by
  rw [total_fine hν hq.nonneg hq.upper]
  refine (ENNReal.ofReal_le_ofReal (h q hq a)).trans_eq ?_
  rw [← mul_assoc, ENNReal.ofReal_mul' (Chain.row_nonneg ..),Chain.row,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => response_nonneg ..)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin
end

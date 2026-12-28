module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Channel.Error

/-! A finite alphabet with an accurate private reconstruction
inherits the local estimate of a Gaussian table. The reconstruction
retains the cell labels, and is integrated out in the conclusion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Channel

open MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open StatisticalMechanics.FixedCenter.Five
open Sensor (LocalWord pad)
open Change (free factor)
open Block (mark meanGap pinsets pinCost)
local notation "Ω" => SpinConfiguration 2

variable {A E I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace E] [Fintype I] {v c : Site} {L n : ℕ} {π : Measure E} [IsProbabilityMeasure π]
    (P : Sensor A c L) (T : E → I × Fin 2 → Observable)
    (hT : ∀ e i, Measurable (T e i)) (hm : ∀ i, Measurable fun p : E × Ω => T p.1 i p.2)
    (ht : ∀ e i, Block.Local L (T e i))

variable (D : Decoder (LocalWord A n v) (E × (I × Fin 2 → ℝ)) (π.prod volume))

def score (a : A) (w : LocalWord A n v) :=
  ∫ σ, (P.slice n v σ).mass w * P.localError v (pad a w) σ ∂(free c L v).toMeasure

omit [IsProbabilityMeasure π] in
theorem read_score (a : A) :
    (∫ p, D.weight p * score P a (D.word p) ∂π.prod volume) =
      ∫ σ, P.average n v σ ∂(free c L v).toMeasure := by
  rw [D.balance]
  have hi (w : LocalWord A n v) (_ : w ∈ Finset.univ) :=
    ((P.slice_test w).mul (P.localError_test v (pad a w))).integrable (free c L v).toMeasure
  simp_rw [P.average_slice a,P.likelihood_slice]
  rw [integral_finsetSum _ hi]
  rfl

include ht

omit [MeasurableSingletonClass A] [IsProbabilityMeasure π] in
theorem score_le (a : A) (p : E × (I × Fin 2 → ℝ)) (hp : 0 < D.weight p) :
    D.weight p * score P a (D.word p) ≤ cost c L v T hT p + factor * error P T D p := by
  let w := pad a (D.word p)
  have hf : 0 < ((2 * Real.pi) ^ Fintype.card I)⁻¹ := by positivity
  have h := compare c L v (P.restricted_measurable w v) (hT p.1) (P.restricted_local w v)
    (ht p.1) 0 p.2 hp hf
  unfold w at h
  simp_rw [P.likelihood_slice,← Posterior.gaussian_product] at h
  unfold score
  rw [← integral_const_mul]
  simp_rw [← mul_assoc (D.weight p)]
  exact h

include hm

theorem transfer :
    (∫ σ, P.average n v σ ∂(free c L v).toMeasure) ≤
      (∫ p, cost c L v T hT p ∂π.prod volume) +
        factor * ∫ p, error P T D p ∂π.prod volume := by
  obtain ⟨a⟩ := (P.read (exterior 0) v).nonempty
  have hc := (cost_eq c L v π T hT hm).1
  have hd := (integrable_error P T hm D).const_mul factor
  rw [← read_score P D a,← integral_const_mul,← integral_add hc hd]
  refine integral_mono_of_nonneg ?_ (hc.add hd) (D.positive.mono fun p =>
    score_le P T hT ht D a p)
  exact D.positive.mono fun p hp => mul_nonneg hp.le
    (integral_nonneg fun σ => mul_nonneg ((P.slice n v σ).positive _).le
      (P.localError_mem ..).1)

theorem estimate {δ ξ : ℝ} (hξ : 0 ≤ ξ)
    (hg : ∀ J ∈ pinsets v, (∫ e, meanGap c L (T e) (hT e) v J ∂π) ≤ ξ)
    (hd : (∫ σ, ∫ p, residual P T D p σ ∂π.prod volume ∂(free c L v).toMeasure) ≤ δ) :
    (∫ σ, P.average n v σ ∂(free c L v).toMeasure) ≤ pinCost * ξ + factor * δ := by
  refine (transfer P T hT hm ht D).trans (add_le_add (cost_le c L v π T hT hm hξ hg)
    (mul_le_mul_of_nonneg_left ?_ Change.factor_pos.le))
  exact (error_eq P T hm D).trans_le hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Channel
end

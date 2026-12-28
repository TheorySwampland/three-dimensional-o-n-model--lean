module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Freeze

/-!
# Vanishing of the first test difference

The observation radius may be a fractional power of the physical
half-width, including any exponent strictly above three quarters.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}
variable {n : ℕ} {B d : ℝ} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

open Slice

/-- Estimate in the product coordinates of the magnetic insertion. -/
theorem magneticSplit_frozen_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : Spacing, t.val ≤ 1 → ∀ u : ℝ, t.val ≤ u → u ≤ 1 →
      ∀ k : Fin n, (∫ q in {q : Point 2 × Config 2 n | ‖q.2 k - q.1‖ ≤ d*u},
        |magneticSplitDensity K Δ B f A (Real.sqrt 2 * t.val) q -
          Leg.frozen K Δ B t f A k (Fin.cons q.1 q.2)|) ≤ C * u * (u / t.val)^3 := by
  classical
  obtain ⟨C,hC,hc⟩ := Leg.freeze_bound hν hS h B hf hA hd
  refine ⟨C,hC,?_⟩
  intro t ht u hu hu' k
  have hm : MeasurableSet {q : Point 2 × Config 2 n | ‖q.2 k - q.1‖ ≤ d*u} :=
    measurableSet_le (by fun_prop) measurable_const
  refine le_trans (le_of_eq ?_) (hc t ht u hu hu' k).2
  rw [← integral_indicator hm, ← integral_indicator (Leg.measurable_ball k _), ← integral_cons]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp [Set.indicator, Leg.ball]

theorem magneticSplit_frozen_power (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hd : 0 ≤ d)
    {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : Spacing, t.val ≤ 1 → ∀ k : Fin n,
      (∫ q in {q : Point 2 × Config 2 n | ‖q.2 k - q.1‖ ≤ d * t.val ^ γ},
        |magneticSplitDensity K Δ B f A (Real.sqrt 2 * t.val) q -
          Leg.frozen K Δ B t f A k (Fin.cons q.1 q.2)|) ≤ C * t.val ^ (4*γ - 3) := by
  obtain ⟨C,hC,hc⟩ := magneticSplit_frozen_bound hν hS h B hf hA hd
  refine ⟨C,hC,?_⟩
  intro t ht k
  have hu : t.val ≤ t.val ^ γ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge t.property ht hγ'
  refine (hc t ht _ hu (Real.rpow_le_one t.property.le ht hγ) k).trans_eq ?_
  have h3 : t.val ^ (3:ℝ) = t.val ^ (3:ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast t.val 3
  have h4 : (t.val ^ γ) ^ (4:ℝ) = (t.val ^ γ) ^ (4:ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast (t.val ^ γ) 4
  rw [Real.rpow_sub t.property, mul_comm (4:ℝ), Real.rpow_mul t.property.le,
    h3, h4, div_pow]
  ring

theorem magneticSplit_frozen_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hd : 0 ≤ d)
    {γ : ℝ} (hγ : 3/4 < γ) (hγ' : γ ≤ 1) (k : Fin n) :
    Tendsto (fun t : Spacing =>
      ∫ q in {q : Point 2 × Config 2 n | ‖q.2 k - q.1‖ ≤ d * t.val ^ γ},
        |magneticSplitDensity K Δ B f A (Real.sqrt 2 * t.val) q -
          Leg.frozen K Δ B t f A k (Fin.cons q.1 q.2)|) atBot (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := magneticSplit_frozen_power hν hS h B hf hA hd (by linarith : 0 ≤ γ) hγ'
  have hpos : 0 < 4*γ - 3 := by linarith
  have hp := tendsto_spacing_zero.rpow_const (p := 4*γ - 3) (Or.inr hpos.le)
  rw [Real.zero_rpow hpos.ne'] at hp
  have hlim := hp.const_mul C
  rw [mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) _ hlim
  filter_upwards [eventually_le_atBot (⟨1,one_pos⟩ : Spacing)] with t ht
  exact hc t ht k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end

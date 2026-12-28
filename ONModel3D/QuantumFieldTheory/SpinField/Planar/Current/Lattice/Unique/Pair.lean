module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-!
# One bound for all pairs of samples

The contraction factor is a small power of the radius. The pairing of two
samples is then at most the power -8/5 of the radius times a function with
an integrable singularity on the diagonal. Its double integral over a set
grows only with the volume of the set.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Scaling.Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Net.Window (Atom Interior raw placed reflected radial contraction total)
open Stress.Shear.Positive (Magnetic)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {C : ℝ}
    {hm : HasProducts μ} {v : Fin 3 → Magnetic K Δ} {A : Fin 3 → Spacing → Spacing → Point 2 → Space μ}


/-- The contraction used at radius r. -/
@[expose] def tune (r : Spacing) : Spacing := ⟨r.val ^ (1 / 100 : ℝ), Real.rpow_pos_of_pos r.property _⟩

theorem tune_le {r : Spacing} (hr : r.val ≤ 1) : (tune r).val ≤ 1 :=
  Real.rpow_le_one r.property.le hr (by norm_num)

theorem tune_pow (r : Spacing) (q : ℝ) : (tune r).val ^ q = r.val ^ (q / 100) := by
  change (r.val ^ (1 / 100 : ℝ)) ^ q = _
  rw [← Real.rpow_mul r.property.le]
  congr 1
  ring

/-- The singular weight of a displacement. -/
@[expose] def singular (u : Point 2) : ℝ := ‖u‖ ^ (-(5 / 2) : ℝ) + 1

theorem singular_nonneg (u : Point 2) : 0 ≤ singular u := by
  unfold singular
  positivity

theorem singular_integrable (B : ℝ) :
    IntegrableOn singular (Metric.closedBall (0 : Point 2) B) := by
  have hD := isCompact_closedBall (0 : Point 2) B
  have hs : IntegrableOn (fun v : Point 2 => ‖v‖ ^ (-(5 / 2) : ℝ)) (Metric.closedBall 0 B) := by
    have hdim : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
    refine LocallyIntegrable.integrableOn_isCompact ?_ hD
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 5 / 2) (by omega)
      (by rw [hdim]; norm_num) (Eventually.of_forall fun v => ?_)
      (Measurable.aestronglyMeasurable (by fun_prop))
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
  exact hs.add (integrableOn_const hD.measure_lt_top.ne)

theorem Sampler.pair (hA : Sampler K hm Δ v 402 C A) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ) {D : VectorKernel}
    (hD : Neutral K Δ D v) (hC : 0 ≤ C) {V : ℝ} (hV : ∀ i, ‖v i‖ ≤ V) (i j : Fin 3)
    {r : Spacing} (hr : r.val ≤ 1) {x y : Point 2} (hxy : x ≠ y) :
    |⟪A i r (tune r) x,A j r (tune r) y⟫| ≤
      (6 * C ^ 2 + 16 * C * V + 3 * C ^ 2) * r.val ^ (-(8 / 5) : ℝ) * singular (x - y) := by
  have hr₀ : 0 < r.val := r.property
  have hV₀ : 0 ≤ V := (norm_nonneg _).trans (hV 0)
  have ht := tune_le hr
  let ℓ := radius (x - y)
  have hℓ : 0 < ℓ := Stress.Geometry.radius_pos (sub_ne_zero.mpr hxy)
  have hn : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hnℓ : ‖x - y‖ ≤ ℓ := Scaling.Collision.norm_le_radius _
  have hsing : ℓ ^ (-(5 / 2) : ℝ) ≤ ‖x - y‖ ^ (-(5 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hn hnℓ (by norm_num)
  let q := r.val ^ (-(8 / 5) : ℝ)
  have hq : 0 ≤ q := Real.rpow_nonneg hr₀.le _
  have hs₀ : 0 ≤ ‖x - y‖ ^ (-(5 / 2) : ℝ) := Real.rpow_nonneg hn.le _
  have ht2 : ((tune r).val ^ 2)⁻¹ = r.val ^ (-(1 / 50) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (tune r).property.le, tune_pow]
    norm_num
  rcases lt_or_ge ℓ (2 * r.val) with hnear | hfar
  · have hb (k : Fin 3) (u : Point 2) : ‖A k r (tune r) u‖ ≤ C * r.val ^ (-(101 / 50) : ℝ) := by
      refine (hA.bound k r (tune r) ht u).trans_eq ?_
      rw [mul_inv, ht2, ← Real.rpow_natCast r.val 2, ← Real.rpow_neg hr₀.le, ← Real.rpow_add hr₀]
      norm_num
    have h₁ := (abs_real_inner_le_norm (A i r (tune r) x) (A j r (tune r) y)).trans
      (mul_le_mul (hb i x) (hb j y) (norm_nonneg _) (by positivity))
    have h₂ : r.val ^ (-(101 / 50) : ℝ) * r.val ^ (-(101 / 50) : ℝ) ≤
        q * (6 * ℓ ^ (-(5 / 2) : ℝ)) := by
      have h2r : (2 * r.val) ^ (-(5 / 2) : ℝ) ≤ ℓ ^ (-(5 / 2) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hℓ hnear.le (by norm_num)
      rw [Real.mul_rpow (by norm_num) hr₀.le] at h2r
      have h6 : (1 : ℝ) ≤ 6 * 2 ^ (-(5 / 2) : ℝ) := by
        have : (2 : ℝ) ^ (5 / 2 : ℝ) ≤ 6 := by
          rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
            Real.rpow_two, ← Real.sqrt_eq_rpow]
          have : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          linarith only [this]
        rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, one_le_div (by positivity)]
        exact this
      have h₃ : r.val ^ (-(101 / 50) : ℝ) * r.val ^ (-(101 / 50) : ℝ) ≤
          q * r.val ^ (-(5 / 2) : ℝ) := by
        rw [← Real.rpow_add hr₀, ← Real.rpow_add hr₀]
        exact Real.rpow_le_rpow_of_exponent_ge hr₀ hr (by norm_num)
      refine h₃.trans (mul_le_mul_of_nonneg_left ?_ hq)
      have hr5 : 0 ≤ r.val ^ (-(5 / 2) : ℝ) := Real.rpow_nonneg hr₀.le _
      calc
        r.val ^ (-(5 / 2) : ℝ) ≤ (6 * 2 ^ (-(5 / 2) : ℝ)) * r.val ^ (-(5 / 2) : ℝ) :=
          le_mul_of_one_le_left hr5 h6
        _ = 6 * (2 ^ (-(5 / 2) : ℝ) * r.val ^ (-(5 / 2) : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2r (by norm_num)
    have h₄ : C * r.val ^ (-(101 / 50) : ℝ) * (C * r.val ^ (-(101 / 50) : ℝ)) ≤
        C ^ 2 * (q * (6 * ‖x - y‖ ^ (-(5 / 2) : ℝ))) := by
      rw [show C * r.val ^ (-(101 / 50) : ℝ) * (C * r.val ^ (-(101 / 50) : ℝ)) =
        C ^ 2 * (r.val ^ (-(101 / 50) : ℝ) * r.val ^ (-(101 / 50) : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsing (by norm_num)) hq)) (sq_nonneg _)
    refine (h₁.trans h₄).trans ?_
    change _ ≤ _ * q * (‖x - y‖ ^ (-(5 / 2) : ℝ) + 1)
    have hw := mul_nonneg hq hs₀
    nlinarith only [mul_nonneg (mul_nonneg hC hV₀) hw, mul_nonneg (mul_nonneg hC hV₀) hq,
      mul_nonneg (sq_nonneg C) hw, mul_nonneg (sq_nonneg C) hq]
  · have h₁ := hA.far hν hS h hD hC hV i j ht hfar
    rw [ht2, tune_pow] at h₁
    have h₂ : r.val ^ (((402 : ℝ) - 2) / 100) * (r.val ^ 4)⁻¹ = 1 := by
      rw [show ((402 : ℝ) - 2) / 100 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact mul_inv_cancel₀ (pow_ne_zero _ hr₀.ne')
    have h₃ : r.val ^ (-(1 / 50) : ℝ) * (ℓ ^ 4)⁻¹ ≤ q * ℓ ^ (-(5 / 2) : ℝ) := by
      have hrl : r.val ≤ ℓ := by linarith only [hfar, hr₀]
      rw [← Real.rpow_natCast, ← Real.rpow_neg hℓ.le,
        show -((4 : ℕ) : ℝ) = -(3 / 2) + -(5 / 2) by norm_num, Real.rpow_add hℓ, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hℓ.le _)
      calc
        _ ≤ r.val ^ (-(1 / 50) : ℝ) * r.val ^ (-(3 / 2) : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr₀ hrl (by norm_num))
            (Real.rpow_nonneg hr₀.le _)
        _ ≤ q := by
          rw [← Real.rpow_add hr₀]
          exact Real.rpow_le_rpow_of_exponent_ge hr₀ hr (by norm_num)
    have h₄ : r.val ^ (-(1 / 50) : ℝ) ≤ q :=
      Real.rpow_le_rpow_of_exponent_ge hr₀ hr (by norm_num)
    refine h₁.trans ?_
    change C * r.val ^ (-(1 / 50) : ℝ) * (16 * V * (ℓ ^ 4)⁻¹ + _) ≤
      _ * q * (‖x - y‖ ^ (-(5 / 2) : ℝ) + 1)
    rw [mul_assoc (3 * C), h₂, mul_one]
    have hw := mul_nonneg hq hs₀
    have h₅ := h₃.trans (mul_le_mul_of_nonneg_left hsing hq)
    have h₆ := mul_le_mul_of_nonneg_left h₅ (mul_nonneg hC hV₀)
    have h₇ := mul_le_mul_of_nonneg_left h₄ (sq_nonneg C)
    nlinarith only [h₆, h₇, mul_nonneg (mul_nonneg hC hV₀) hq, mul_nonneg (sq_nonneg C) hw,
      mul_nonneg (sq_nonneg C) hq]

/-- The double integral of the singular weight over a bounded set. -/
theorem singular_double {T : Set (Point 2)} {B : ℝ} (hT : MeasurableSet T)
    (hB : T ⊆ Metric.closedBall 0 B) :
    let w := fun p : Point 2 × Point 2 => T.indicator 1 p.1 *
      (Metric.closedBall (0 : Point 2) (2 * B)).indicator singular (-p.1 + p.2)
    Integrable w (volume.prod volume) ∧ (∫ p, w p ∂volume.prod volume) =
      volume.real T * ∫ u in Metric.closedBall (0 : Point 2) (2 * B), singular u := by
  intro w
  have hfin : volume T ≠ ⊤ :=
    ((measure_mono hB).trans_lt (isCompact_closedBall (0 : Point 2) B).measure_lt_top).ne
  have h₁ : Integrable (T.indicator (1 : Point 2 → ℝ)) :=
    (integrable_indicator_iff hT).mpr (integrableOn_const hfin)
  have h₂ : Integrable ((Metric.closedBall (0 : Point 2) (2 * B)).indicator singular) :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr (singular_integrable _)
  have hp := measurePreserving_prod_neg_add (volume : Measure (Point 2)) (volume : Measure (Point 2))
  have hi := h₁.mul_prod h₂
  have hi' : AEStronglyMeasurable (fun p : Point 2 × Point 2 => T.indicator (1 : Point 2 → ℝ) p.1 *
      (Metric.closedBall (0 : Point 2) (2 * B)).indicator singular p.2)
      (Measure.map (fun p : Point 2 × Point 2 => (p.1, -p.1 + p.2)) (volume.prod volume)) :=
    hp.map_eq.symm ▸ hi.aestronglyMeasurable
  refine ⟨hp.integrable_comp_of_integrable hi, ?_⟩
  have h₃ := integral_map hp.measurable.aemeasurable hi'
  rw [hp.map_eq] at h₃
  refine h₃.symm.trans ?_
  rw [integral_prod_mul, integral_indicator Metric.isClosed_closedBall.measurableSet,
    integral_indicator_one hT]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end

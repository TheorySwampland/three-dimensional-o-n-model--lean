module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Distant.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Entropy.Logarithm
public import UniqueCFT.Entropy.SubmodularInfo
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Ring

/-! Resampling the exterior conditionally on an intervening record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open Finset MeasureTheory UniqueCFT.Entropy
open Equator.Loop.Time.Light.Wave
open Equator.Prior.Square (shannon)
open Recovery.Plane.Hole
open scoped Real

variable {α : Type} [DecidableEq α] {Y Z W X D : Finset α}
variable (μ : ProbabilityMeasure (α → Bool))

/-- Total variation estimate for replacing the exterior conditional
law given the entire inside by the one given only the annulus. -/
theorem resample_tv (hd : Disjoint W X) (hw : Y ∪ Z = W) (hu : W ∪ X = D)
    (hz : Z ⊆ W) {ε : ℝ} (he : cmi (shannon μ) Y Z X ≤ ε) :
    ∑ w : Pattern W × Pattern X,
      |weight μ ((split hd hu).symm w) -
        weight μ w.1 * Entropy.conditional μ (restrictBits hz w.1) w.2| ≤ 2 * √ε := by
  have hrest : W = D \ X := by
    rw [← hu]
    ext j
    simp only [mem_sdiff, mem_union]
    exact ⟨fun hj => ⟨.inl hj, disjoint_left.mp hd hj⟩, fun hj => hj.1.resolve_right hj.2⟩
  subst hrest
  have hx : X ⊆ D := subset_union_right.trans hu.subset
  let b (p : Pattern D) := weight μ (rest X p) * Entropy.factor μ hx (hz.trans sdiff_subset) p
  have hb (p : Pattern D) : 0 ≤ b p :=
    mul_nonneg (weight_nonneg μ _) (Entropy.factor_nonneg μ _ _ _)
  have hac (p : Pattern D) (hp : 0 < weight μ p) : 0 < b p :=
    mul_pos (hp.trans_le (Entropy.weight_restrict_le μ sdiff_subset p))
      (Entropy.factor_pos μ _ _ hp)
  have hl := Entropy.sum_log_reference μ X ({()} : Finset Unit) (fun _ => X) (fun _ => Z)
    (fun _ => hx) (fun _ => hz.trans sdiff_subset)
  simp only [sum_singleton, prod_singleton] at hl
  have hlog : (∑ p, weight μ p * Real.log (weight μ p / b p)) ≤ ε := by
    refine hl.trans_le (le_trans ?_ he)
    rw [cmi,hw,hu,union_comm Z X]
    exact le_of_eq (by ring)
  rw [← (split hd hu).sum_comp]
  simp only [Equiv.symm_apply_apply]
  exact (Distant.l1_le_entropy (weight_nonneg μ) hb (sum_weight μ D)
    (Entropy.sum_single_reference μ hx hz) hac).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog) zero_le_two)

variable {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω}
    {g : Ω → α → Bool}

/-- Weighted average on the finite bit record as an ordinary integral. -/
theorem record_integral (hg : MeasurePreserving g ρ μ.toMeasure)
    (D : Finset α) (f : Pattern D → ℝ) :
    (∑ p, weight μ p * f p) = ∫ ω, f (readPattern D (g ω)) ∂ρ := by
  have hr : Measurable (readPattern D) := Measurable.of_eval fun _ => measurable_pi_apply _
  have hf : Measurable f := measurable_of_countable f
  calc
    _ = ∫ p, f p ∂μ.toMeasure.map (readPattern D) := by
      rw [integral_fintype Integrable.of_finite]
      refine sum_congr rfl fun p _ => ?_
      rw [smul_eq_mul, Measure.real, Measure.map_apply hr (measurableSet_singleton p)]
      rfl
    _ = ∫ z, f (readPattern D z) ∂μ.toMeasure :=
      integral_map hr.aemeasurable hf.aestronglyMeasurable
    _ = _ := by
      have h := integral_map (μ := ρ) hg.measurable.aemeasurable (hf.comp hr).aestronglyMeasurable
      rw [hg.map_eq] at h
      exact h

/-- The same estimate tested on an arbitrary bounded reading. -/
theorem resample_integral (hg : MeasurePreserving g ρ μ.toMeasure)
    (hd : Disjoint W X) (hw : Y ∪ Z = W) (hz : Z ⊆ W)
    {ε B : ℝ} (he : cmi (shannon μ) Y Z X ≤ ε) (hB : 0 ≤ B)
    {F : Pattern W → Pattern X → ℝ} (hF : ∀ w x, |F w x| ≤ B) :
    |(∫ ω, F (readPattern W (g ω)) (readPattern X (g ω)) ∂ρ) -
     (∫ ω, ∑ x, Entropy.conditional μ (readPattern Z (g ω)) x *
        F (readPattern W (g ω)) x ∂ρ)| ≤ 2 * √ε * B := by
  let e := split hd (rfl : W ∪ X = W ∪ X)
  let b (w : Pattern W × Pattern X) :=
    weight μ w.1 * Entropy.conditional μ (restrictBits hz w.1) w.2
  have hi : (∫ ω, F (readPattern W (g ω)) (readPattern X (g ω)) ∂ρ) =
      ∑ w : Pattern W × Pattern X, weight μ (e.symm w) * F w.1 w.2 := by
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply]
    exact (record_integral μ hg _ (fun p => F (e p).1 (e p).2)).symm
  have hj : (∫ ω, ∑ x, Entropy.conditional μ (readPattern Z (g ω)) x *
        F (readPattern W (g ω)) x ∂ρ) =
      ∑ w : Pattern W × Pattern X, b w * F w.1 w.2 := by
    simp only [Fintype.sum_prod_type, b, mul_assoc, ← mul_sum]
    exact (record_integral μ hg W
      (fun w => ∑ x, Entropy.conditional μ (restrictBits hz w) x * F w x)).symm
  rw [hi,hj,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (resample_tv μ hd hw rfl hz he) hB)
  rw [sum_mul]
  refine sum_le_sum fun w _ => ?_
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hF _ _) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end

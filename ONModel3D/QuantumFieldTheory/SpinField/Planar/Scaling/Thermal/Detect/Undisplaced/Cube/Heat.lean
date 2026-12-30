module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Prediction
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tested
import Mathlib.MeasureTheory.Function.L2Space

/-! A reading that is small in the row is small in the free cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect

open Stress Stress.Fixed Stress.Fixed.Construction

section

variable {β : ℝ}

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics ProbabilityTheory

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {r : ℕ} {X : Observable} {γ c C H t : ℝ}

/-- Cut at a deterministic threshold. No logarithm of the probability
of the exceptional set enters the statement. -/
theorem ReverseAt.abs_le (hp : ReverseAt β ν r γ c C) (hH : 0 ≤ H) (ht : 0 < t)
    (hX : Measurable X) (hs : DependsOn X (box r : Set Site))
    (hi : Integrable X ν.toMeasure) (hQ : MemLp X 2 (freeCube β r).toMeasure)
    (h : (∫ σ, |X σ| ∂ν.toMeasure) ≤ t * Real.exp (-H)) :
    (∫ σ, |X σ| ∂(freeCube β r).toMeasure) ≤ t +
      Real.sqrt (∫ σ, X σ ^ 2 ∂(freeCube β r).toMeasure) *
        Real.sqrt (C * Real.exp (-(c * H ^ γ))) := by
  let f : Observable := fun σ => if t ≤ |X σ| then 1 else 0
  have hf : Measurable f :=
    Measurable.ite (measurableSet_le measurable_const hX.abs) measurable_const measurable_const
  have hd : DependsOn f (box r : Set Site) := by
    intro σ τ he
    simp only [f, hs he]
  have h01 (σ) : f σ ∈ Set.Icc (0 : ℝ) 1 := by unfold f; split <;> simp
  have hb : IsBoundedObservable f :=
    ⟨hf, 1, fun σ => (abs_of_nonneg (h01 σ).1).le.trans (h01 σ).2⟩
  have hsq (σ) : f σ ^ 2 = f σ := by unfold f; split <;> simp
  have hrare : (∫ σ, f σ ∂ν.toMeasure) ≤ Real.exp (-H) := by
    apply le_of_mul_le_mul_left _ ht
    rw [← integral_const_mul]
    refine (integral_mono ((hb.integrable ν).const_mul _) hi.abs ?_).trans h
    intro σ
    change t * f σ ≤ |X σ|
    unfold f
    split
    · rwa [mul_one]
    rw [mul_zero]
    exact abs_nonneg _
  have hfree := hp f hf hd h01 H hH hrare
  have hi' := (hQ.integrable (by norm_num)).abs
  have hprod : Integrable (fun σ => |X σ| * f σ) (freeCube β r).toMeasure :=
    hi'.mul_bdd hf.aestronglyMeasurable (c := 1) (.of_forall fun σ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h01 σ).1]
      exact (h01 σ).2)
  have hc := OrderedPhase.Wick.abs_integral_mul_le_sqrt
    (ρ := (freeCube β r).toMeasure) (f := fun σ => |X σ|) (g := f)
    (by simpa only [sq_abs] using hQ.integrable_sq)
    (by simpa only [hsq] using (hb.integrable (freeCube β r)))
  simp only [sq_abs, hsq] at hc
  refine (integral_mono hi' ((integrable_const t).add hprod) ?_).trans ?_
  · intro σ
    change |X σ| ≤ t + |X σ| * f σ
    unfold f
    split
    · rw [mul_one]
      exact le_add_of_nonneg_left ht.le
    rw [mul_zero, add_zero]
    exact le_of_not_ge (by assumption)
  rw [integral_add' (integrable_const t) hprod, integral_const, probReal_univ, one_smul]
  exact add_le_add le_rfl ((le_abs_self _).trans (hc.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfree) (Real.sqrt_nonneg _))))

theorem PreservesWall.memLp (hw : PreservesWall β ν r) (hx : MemLp X 2 ν.toMeasure) :
    MemLp (gibbsAverage β (box (r - 1)) X) 2 ν.toMeasure ∧
    (∫ σ, gibbsAverage β (box (r - 1)) X σ ^ 2 ∂ν.toMeasure) ≤ ∫ σ, X σ ^ 2 ∂ν.toMeasure := by
  have hit := hx.integrable_sq
  have hi := hw.integrable hit
  have hm := (hw.integrable (hx.integrable (by norm_num))).aestronglyMeasurable
  have hs : ∀ᵐ σ ∂ν.toMeasure, gibbsAverage β (box (r - 1)) X σ ^ 2 ≤
      gibbsAverage β (box (r - 1)) (fun τ => X τ ^ 2) σ := by
    have hk : Integrable X (wallKernel β r ∘ₘ ν.toMeasure) := by
      rw [hw]
      exact hx.integrable (by norm_num)
    have hk' : Integrable (fun τ => X τ ^ 2) (wallKernel β r ∘ₘ ν.toMeasure) := by
      rwa [hw]
    rw [Measure.comp_eq_comp_const_apply] at hk hk'
    filter_upwards [hk.ae_of_comp, hk'.ae_of_comp] with σ hσ hσ'
    exact Stiffness.Stem.sq_integral_le
      ((memLp_two_iff_integrable_sq hσ.aestronglyMeasurable).mpr hσ')
  have hi' : Integrable (fun σ => gibbsAverage β (box (r - 1)) X σ ^ 2) ν.toMeasure := by
    refine hi.mono' (hm.aemeasurable.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hs] with σ hσ
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hσ
  exact ⟨(memLp_two_iff_integrable_sq hm).mpr hi',
    (integral_mono_ae hi' hi hs).trans_eq (hw.integral hit).symm⟩

/-- Keep the signed Gibbs update when the cancellation holds only after
conditioning on the distant wall. -/
theorem ReverseAt.prediction_le (hp : ReverseAt β ν r γ c C) (hν : Row β ν)
    (hr : 0 < r) (hH : 0 ≤ H) (ht : 0 < t)
    (hX : Measurable X) (hs : DependsOn X (box r : Set Site))
    (hi : Integrable X ν.toMeasure) (hQ : MemLp X 2 (freeCube β r).toMeasure)
    (h : wallReading β ν X r ≤ t * Real.exp (-H)) :
    prediction β X r ≤ t +
      Real.sqrt (∫ σ, X σ ^ 2 ∂(freeCube β r).toMeasure) *
        Real.sqrt (C * Real.exp (-(c * H ^ γ))) := by
  have hm : Measurable (gibbsAverage β (box (r - 1)) X) :=
    (StronglyMeasurable.integral_kernel (κ := wallKernel β r) hX.stronglyMeasurable).measurable
  have hd := (wall_dependsOn (β := β) hr hX hs).mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  obtain ⟨hq, hsq⟩ := PreservesWall.memLp (wallKernel_preserves hr) hQ
  rw [prediction_wall hX]
  exact (hp.abs_le hH ht hm hd ((preservesWall_state hν r).integrable hi) hq h).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt hsq) (Real.sqrt_nonneg _)))

end

section

variable {β : ℝ}

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Heat
open Stress.Fixed.Construction.Heat

open Real

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {r : ℕ} {X : Observable} {γ c C a D q M U : ℝ}

theorem Weights.prediction (hw : Weights γ c C a D q M)
    (hp : ReverseAt β ν r γ c C) (hν : Row β ν)
    (hr : 0 < r) (hU : 0 < U) (hX : Measurable X) (hs : DependsOn X (box r : Set Site))
    (hi : Integrable X ν.toMeasure) (hQ : MemLp X 2 (freeCube β r).toMeasure)
    (hsmall : wallReading β ν X r ≤ U * (D * M ^ q * exp (-(a * M))))
    (hsq : √(∫ σ, X σ ^ 2 ∂(freeCube β r).toMeasure) ≤ U * (D * M ^ q)) :
    Detect.prediction β X r ≤ 2 * U * exp (-(Heat.rate γ c a * M ^ γ)) := by
  have h₁ := hsmall.trans (mul_le_mul_of_nonneg_left hw.rare hU.le)
  rw [← mul_assoc] at h₁
  refine (hp.prediction_le hν hr hw.positive.le (by positivity) hX hs hi hQ h₁).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hsq (sqrt_nonneg _))).trans ?_
  simpa only [mul_add, ← mul_assoc, mul_comm U (2 : ℝ)] using
    mul_le_mul_of_nonneg_left hw.estimate hU.le

end Heat

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {r : ℕ} {X : Observable} {γ c C a D q M U : ℝ}

theorem Heat.Weights.cutoff (hw : Heat.Weights γ c C a D q M)
    (hp : ReverseAt β ν r γ c C) (hν : Row β ν)
    (hr : 0 < r) (hU : 0 < U) (hX : Measurable X) (hs : DependsOn X (box r : Set Site))
    (hi : Integrable X ν.toMeasure) (hQ : MemLp X 2 (freeCube β r).toMeasure)
    (hsmall : (∫ σ, |X σ| ∂ν.toMeasure) ≤ U * (D * M ^ q * Real.exp (-(a * M))))
    (hsq : Real.sqrt (∫ σ, X σ ^ 2 ∂(freeCube β r).toMeasure) ≤ U * (D * M ^ q)) :
    Detect.prediction β X r ≤ 2 * U * Real.exp (-(Heat.rate γ c a * M ^ γ)) :=
  (Heat.Weights.prediction hw) hp hν hr hU hX hs hi hQ
    (((preservesWall_state hν r).le_integral hr hX hs hi).trans hsmall) hsq

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
end

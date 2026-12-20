module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Plane
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The zero-field Ward identity, differentiated under the compact spin
integral. The real tilt and the finite coefficients are arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter
open scoped Topology

private theorem integral_derivative_zero {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (ρ : ProbabilityMeasure Ω)
    (A D : ℝ → Ω → ℝ) (hA : ∀ s, Continuous (A s))
    (hD : Continuous (fun p : ℝ × Ω => D p.1 p.2))
    (hd : ∀ s ω, HasDerivAt (fun r => A r ω) (D s ω) s)
    (hc : ∀ s, (∫ ω, A s ω ∂ρ.toMeasure) = ∫ ω, A 0 ω ∂ρ.toMeasure) :
    (∫ ω, D 0 ω ∂ρ.toMeasure) = 0 := by
  have hb := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_univ (X := Ω))
  obtain ⟨C,hC⟩ := hb.exists_bound_of_continuousOn hD.continuousOn
  have h0 : Continuous (D 0) := hD.comp (continuous_const.prodMk continuous_id)
  have hint := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ρ.toMeasure)
    (F := A) (F' := D) (bound := fun _ => C)
    (x₀ := (0 : ℝ)) (s := Set.Icc (-1) 1) (Icc_mem_nhds (by norm_num) one_pos)
    (Eventually.of_forall fun s => (hA s).aestronglyMeasurable)
    ((hA 0).integrable_of_hasCompactSupport (.of_compactSpace _)) h0.aestronglyMeasurable
    (Eventually.of_forall fun ω s hs => hC (s,ω) ⟨hs,Set.mem_univ _⟩) (integrable_const _)
    (Eventually.of_forall fun ω s _ => hd s ω)
  exact hint.2.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq (Eventually.of_forall hc))

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- Differentiate a smooth scalar function of one axis times a
transverse coordinate under the common rotation. -/
theorem IsSpinSymmetric.ward_function (hs : IsSpinSymmetric ν) (hij : i ≠ j)
    (S : Finset Site) (c : Site → ℝ) {g d : ℝ → ℝ}
    (hg : Continuous g) (hd : Continuous d) (hg' : ∀ x, HasDerivAt g (d x) x) :
    (∫ σ, weightedSpin S c σ i * g (weightedSpin S c σ i) ∂ν.toMeasure) =
      ∫ σ, (weightedSpin S c σ j)^2 * d (weightedSpin S c σ i) ∂ν.toMeasure := by
  let X (σ : SpinConfiguration N) := weightedSpin S c σ i
  let Y (σ : SpinConfiguration N) := weightedSpin S c σ j
  have hx : Continuous X := continuous_weightedSpin_apply N S c i
  have hy : Continuous Y := continuous_weightedSpin_apply N S c j
  let A (s : ℝ) (σ : SpinConfiguration N) := Real.cos s * X σ + Real.sin s * Y σ
  let B (s : ℝ) (σ : SpinConfiguration N) := Real.cos s * Y σ - Real.sin s * X σ
  have hdA (s : ℝ) (σ) : HasDerivAt (fun r => A r σ) (B s σ) s := by
    have h := ((Real.hasDerivAt_cos s).mul_const (X σ)).add
      ((Real.hasDerivAt_sin s).mul_const (Y σ))
    refine h.congr_deriv ?_
    unfold B
    ring
  have hdB (s : ℝ) (σ) : HasDerivAt (fun r => B r σ) (-A s σ) s := by
    have h := ((Real.hasDerivAt_cos s).mul_const (Y σ)).sub
      ((Real.hasDerivAt_sin s).mul_const (X σ))
    refine h.congr_deriv ?_
    unfold A
    ring
  let H (s : ℝ) (σ) := B s σ * g (A s σ)
  let D (s : ℝ) (σ) := B s σ ^ 2 * d (A s σ) - A s σ * g (A s σ)
  have hder (s : ℝ) (σ) : HasDerivAt (fun r => H r σ) (D s σ) s := by
    have h := (hdB s σ).mul ((hg' (A s σ)).comp s (hdA s σ))
    refine h.congr_deriv ?_
    simp only [D,Function.comp_apply]
    ring
  have hH (s) : Continuous (H s) := by unfold H A B; fun_prop
  have hD : Continuous fun p : ℝ × SpinConfiguration N => D p.1 p.2 := by
    unfold D A B
    fun_prop
  have hrot (s : ℝ) : (∫ σ, H s σ ∂ν.toMeasure) = ∫ σ, H 0 σ ∂ν.toMeasure := by
    have hc : Continuous fun σ => Y σ * g (X σ) := hy.mul (hg.comp hx)
    simpa only [H, A, B, X, Y, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero, sub_zero,
      weightedSpin_rotate, planeRotation_first, planeRotation_second] using
        hs.integral_rotate (planeRotation hij s) hc
  have h := integral_derivative_zero ν H D hH hD hder hrot
  have hi : Integrable (fun σ => Y σ ^ 2 * d (X σ)) ν.toMeasure :=
    ((hy.pow 2).mul (hd.comp hx)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun σ => X σ * g (X σ)) ν.toMeasure :=
    (hx.mul (hg.comp hx)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [D,A,B,Real.cos_zero,Real.sin_zero,one_mul,zero_mul,add_zero,sub_zero] at h
  rw [integral_sub hi hj,sub_eq_zero] at h
  exact h.symm

/-- Rotate the longitudinal and transverse coordinates in a common plane,
and differentiate the invariant tilted transverse expectation at angle zero. -/
theorem IsSpinSymmetric.ward (hs : IsSpinSymmetric ν) (hij : i ≠ j)
    (S : Finset Site) (c : Site → ℝ) (t : ℝ) :
    (∫ σ, weightedSpin S c σ i * Real.exp (t * weightedSpin S c σ i) ∂ν.toMeasure) =
      t * ∫ σ, (weightedSpin S c σ j)^2 * Real.exp (t * weightedSpin S c σ i) ∂ν.toMeasure := by
  have h := hs.ward_function hij S c (g := fun x => Real.exp (t*x))
    (d := fun x => t * Real.exp (t*x)) (by fun_prop) (by fun_prop) (fun x => by
      simpa only [mul_one,mul_comm] using ((hasDerivAt_id' x).const_mul t).exp)
  simpa only [mul_left_comm _ t,integral_const_mul] using h

theorem IsSpinSymmetric.ward_power (hs : IsSpinSymmetric ν) (hij : i ≠ j)
    (S : Finset Site) (c : Site → ℝ) (k : ℕ) :
    (∫ σ, (weightedSpin S c σ i)^(k+2) ∂ν.toMeasure) =
      ((k:ℝ)+1) * ∫ σ, (weightedSpin S c σ i)^k * (weightedSpin S c σ j)^2 ∂ν.toMeasure := by
  have h := hs.ward_function hij S c (g := fun x => x^(k+1))
    (d := fun x => ((k:ℝ)+1)*x^k) (by fun_prop) (by fun_prop) (fun x => by
      simpa only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] using hasDerivAt_pow (k+1) x)
  have h1 (x : ℝ) : x * x^(k+1) = x^(k+2) := (pow_succ' x (k+1)).symm
  have h2 (x y : ℝ) : y^2 * (((k:ℝ)+1)*x^k) = ((k:ℝ)+1)*(x^k*y^2) := by ring
  simpa only [h1,h2,integral_const_mul] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end

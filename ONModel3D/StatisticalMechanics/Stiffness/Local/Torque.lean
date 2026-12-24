module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Angle
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Gap.Slope
import Mathlib.Tactic.Linarith

/-! The torque is the weighted divergence of the products of the two means, and
its partial derivative in each angle is at least the field there times this
product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open Gap (HasPartial)
open scoped Classical

variable {V : Type} [Fintype V] {J : V → V → ℝ} {ℓ r : V → ℝ}

section Partial

variable {f g f' g' : (V → ℝ) → ℝ} {i : V}

omit [Fintype V] in
theorem partial_mul (hf : HasPartial f f' i) (hg : HasPartial g g' i) :
    HasPartial (fun t => f t * g t) (fun t => f' t * g t + f t * g' t) i := fun t => by
  simpa using (hf t).fun_mul (hg t)

omit [Fintype V] in
theorem partial_sub (hf : HasPartial f f' i) (hg : HasPartial g g' i) :
    HasPartial (fun t => f t - g t) (fun t => f' t - g' t) i := fun t => (hf t).fun_sub (hg t)

theorem partial_sum {F F' : V → (V → ℝ) → ℝ} (h : ∀ j, HasPartial (F j) (F' j) i) :
    HasPartial (fun t => ∑ j, F j t) (fun t => ∑ j, F' j t) i :=
  fun t => HasDerivAt.fun_sum fun j _ => h j t

omit [Fintype V] in
theorem partial_const_mul (c : ℝ) (hf : HasPartial f f' i) :
    HasPartial (fun t => c * f t) (fun t => c * f' t) i := fun t => (hf t).const_mul c

end Partial

omit [Fintype V] in
theorem cosines_update (t : V → ℝ) (i : V) (s : ℝ) :
    cosines (Function.update t i s) = Function.update (cosines t) i (Real.cos s) := by
  ext j
  by_cases h : j = i
  · subst h; simp [cosines]
  · simp [cosines, h]

omit [Fintype V] in
theorem sines_update (t : V → ℝ) (i : V) (s : ℝ) :
    sines (Function.update t i s) = Function.update (sines t) i (Real.sin s) := by
  ext j
  by_cases h : j = i
  · subst h; simp [sines]
  · simp [sines, h]

omit [Fintype V] in
/-- The chain rule for functions of the first lengths. -/
theorem partial_cosines {Φ Φ' : (V → ℝ) → ℝ} {i : V} (h : HasPartial Φ Φ' i) :
    HasPartial (fun t => Φ (cosines t)) (fun t => -sines t i * Φ' (cosines t)) i := fun t => by
  have h1 := (h (cosines t)).comp (t i) (Real.hasDerivAt_cos (t i))
  simp only [cosines_update]
  exact h1.congr_deriv (by simp only [sines, mul_comm])

omit [Fintype V] in
theorem partial_sines {Φ Φ' : (V → ℝ) → ℝ} {i : V} (h : HasPartial Φ Φ' i) :
    HasPartial (fun t => Φ (sines t)) (fun t => cosines t i * Φ' (sines t)) i := fun t => by
  have h1 := (h (sines t)).comp (t i) (Real.hasDerivAt_sin (t i))
  simp only [sines_update]
  exact h1.congr_deriv (by simp only [cosines, mul_comm])

omit [Fintype V] in
theorem partial_length (i j : V) :
    HasPartial (fun a : V → ℝ => a j) (fun _ => if j = i then 1 else 0) i := fun a => by
  by_cases h : j = i
  · subst h
    simpa using hasDerivAt_id' (a j)
  · simpa [h] using hasDerivAt_const (a i) (a j)

omit [Fintype V] in
theorem continuous_cosines : Continuous (cosines (V := V)) :=
  continuous_pi fun i => Real.continuous_cos.comp (continuous_apply i)

omit [Fintype V] in
theorem continuous_sines : Continuous (sines (V := V)) :=
  continuous_pi fun i => Real.continuous_sin.comp (continuous_apply i)

/-- The unnormalized means in the direction of their own lengths. -/
theorem moment_pull (J : V → V → ℝ) (ℓ a : V → ℝ) (i : V) :
    moment J ℓ a (fun σ => sgn (σ i) * pull J ℓ a i σ) =
      ∑ j, (J i j + J j i) * (a j * moment J ℓ a fun σ => sgn (σ j)) +
        ℓ i * part (scaled J a) (scaledField ℓ a) := by
  have e (σ : V → Bool) : mass (scaled J a) (scaledField ℓ a) σ *
      (sgn (σ i) * pull J ℓ a i σ) =
      ∑ j, (J i j + J j i) * (a j * (mass (scaled J a) (scaledField ℓ a) σ * sgn (σ j))) +
        ℓ i * mass (scaled J a) (scaledField ℓ a) σ := by
    rw [pull, ← mul_assoc (sgn (σ i)), sgn_sq, one_mul, mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring
  simp only [moment, e, Finset.sum_add_distrib, part, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The product of the unnormalized means of the two signs at a site. -/
def flux (J : V → V → ℝ) (ℓ r : V → ℝ) (i : V) (t : V → ℝ) : ℝ :=
  moment J ℓ (cosines t) (fun σ => sgn (σ i)) * moment J r (sines t) fun σ => sgn (σ i)

theorem flux_eq (J : V → V → ℝ) (ℓ r : V → ℝ) (i : V) (t : V → ℝ) :
    flux J ℓ r i t = angleWeight J ℓ r t * (firstMean J ℓ t i * secondMean J r t i) := by
  have h1 := (part_pos (scaled J (cosines t)) (scaledField ℓ (cosines t))).ne'
  have h2 := (part_pos (scaled J (sines t)) (scaledField r (sines t))).ne'
  simp only [flux, angleWeight, firstMean, secondMean, mean, average, moment]
  field_simp

/-- The partial derivative of the flux in its own angle. -/
def fluxSlope (J : V → V → ℝ) (ℓ r : V → ℝ) (i : V) (t : V → ℝ) : ℝ :=
  -sines t i * moment J ℓ (cosines t) (fun σ => sgn (σ i) * pull J ℓ (cosines t) i σ) *
      moment J r (sines t) (fun σ => sgn (σ i)) +
    moment J ℓ (cosines t) (fun σ => sgn (σ i)) *
      (cosines t i * moment J r (sines t) fun σ => sgn (σ i) * pull J r (sines t) i σ)

theorem hasPartial_flux (J : V → V → ℝ) (ℓ r : V → ℝ) (i : V) :
    HasPartial (flux J ℓ r i) (fluxSlope J ℓ r i) i :=
  partial_mul
    (partial_cosines (Φ := fun a => moment J ℓ a fun σ => sgn (σ i))
      fun a => hasDerivAt_moment J ℓ a i _)
    (partial_sines (Φ := fun a => moment J r a fun σ => sgn (σ i))
      fun a => hasDerivAt_moment J r a i _)

theorem continuous_fluxSlope (J : V → V → ℝ) (ℓ r : V → ℝ) (i : V) :
    Continuous (fluxSlope J ℓ r i) := by
  have hc := continuous_cosines (V := V)
  have hs := continuous_sines (V := V)
  have h1 (ℓ : V → ℝ) : Continuous fun a => moment J ℓ a fun σ => sgn (σ i) * pull J ℓ a i σ :=
    continuous_moment J ℓ fun σ => continuous_const.mul (continuous_pull J ℓ i σ)
  have h2 (ℓ : V → ℝ) : Continuous fun a => moment J ℓ a fun σ => sgn (σ i) :=
    continuous_moment J ℓ fun σ => continuous_const
  exact ((((continuous_apply i).comp hs).neg.mul ((h1 ℓ).comp hc)).mul ((h2 r).comp hs)).add
    (((h2 ℓ).comp hc).mul (((continuous_apply i).comp hc).mul ((h1 r).comp hs)))

/-- The bonds do not contribute to the total divergence. -/
theorem sum_fluxSlope (J : V → V → ℝ) (ℓ r t : V → ℝ) :
    ∑ i, fluxSlope J ℓ r i t = -(angleWeight J ℓ r t * torque J ℓ r t) := by
  let A (i : V) := moment J ℓ (cosines t) fun σ => sgn (σ i)
  let B (i : V) := moment J r (sines t) fun σ => sgn (σ i)
  let X := part (scaled J (cosines t)) (scaledField ℓ (cosines t))
  let Y := part (scaled J (sines t)) (scaledField r (sines t))
  have hA (i : V) : firstMean J ℓ t i * X = A i := div_mul_cancel₀ _ (part_pos _ _).ne'
  have hB (i : V) : secondMean J r t i * Y = B i := div_mul_cancel₀ _ (part_pos _ _).ne'
  have h1 (i : V) : fluxSlope J ℓ r i t =
      (∑ j, (J i j + J j i) * ((cosines t i * A i) * (sines t j * B j)) -
        ∑ j, (J i j + J j i) * ((sines t i * B i) * (cosines t j * A j))) +
      (r i * cosines t i * A i * Y - ℓ i * sines t i * B i * X) := by
    rw [fluxSlope, moment_pull, moment_pull]
    change -sines t i * (∑ j, (J i j + J j i) * (cosines t j * A j) + ℓ i * X) * B i +
      A i * (cosines t i * (∑ j, (J i j + J j i) * (sines t j * B j) + r i * Y)) = _
    have e1 : ∑ j, (J i j + J j i) * ((cosines t i * A i) * (sines t j * B j)) =
        cosines t i * A i * ∑ j, (J i j + J j i) * (sines t j * B j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ j, (J i j + J j i) * ((sines t i * B i) * (cosines t j * A j)) =
        sines t i * B i * ∑ j, (J i j + J j i) * (cosines t j * A j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2]
    ring
  have h2 : ∑ i, ∑ j, (J i j + J j i) * ((cosines t i * A i) * (sines t j * B j)) =
      ∑ i, ∑ j, (J i j + J j i) * ((sines t i * B i) * (cosines t j * A j)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, h2, sub_self, zero_add]
  rw [angleWeight, torque, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hA, ← hB]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end

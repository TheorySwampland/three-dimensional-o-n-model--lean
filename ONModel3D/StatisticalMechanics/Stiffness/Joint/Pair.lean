module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Closure
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Newton

/-! Covariances of the joint field. The gradient part of a current test has the
contact coefficient, its divergence-free part the coefficient `κ`. The Newton
pairing of the divergences reads the gradient part. The mean of a current and a
spin is fixed by the rotation of the spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase (newtonPair newtonPair_add_left
  newtonPair_smul_left newtonPair_symm)
open QuantumFieldTheory.SpinField.Critical (RealTest)

/-- The Newton pairing of a divergence with a fixed test. -/
def newtonLinear (f : RealTest) : (Fin 3 → RealTest) →ₗ[ℝ] ℝ where
  toFun u := newtonPair (div u) f
  map_add' u w :=
    (congrArg (newtonPair · f) (map_add divLinear u w)).trans (newtonPair_add_left _ _ f)
  map_smul' t u :=
    (congrArg (newtonPair · f) (map_smul divLinear t u)).trans (newtonPair_smul_left t _ f)

theorem newtonLinear_apply (f : RealTest) (u : Fin 3 → RealTest) :
    newtonLinear f u = newtonPair (div u) f := rfl

namespace System

variable {𝒜 : Type} [CommRing 𝒜] [Algebra ℝ 𝒜] {κ c m : ℝ} {S : System 𝒜 κ c m}

private theorem sq_add_le (x y z : ℝ) : (x - y - z)^2 ≤ 3 * (x^2 + y^2 + z^2) := by
  nlinarith only [sq_nonneg (x + y), sq_nonneg (x + z), sq_nonneg (y - z)]

/-- The covariance of two currents. -/
theorem pair_current {u w : Fin 3 → RealTest} (hu : Compact u) (hw : Compact w) :
    S.mean (S.field (cur u) * S.field (cur w)) =
      κ * dot u w + (c - κ) * newtonPair (div u) (div w) := by
  obtain ⟨C, hC, hb⟩ := exists_against_bound S
  have h1 (v : Fin 3 → RealTest) : (S.against (S.field (cur w)) - κ • dotForm.flip w -
      (c - κ) • newtonLinear (div w)) v = S.mean (S.field (cur v) * S.field (cur w)) -
        κ * dot v w - (c - κ) * newtonPair (div v) (div w) := rfl
  have hn := newtonPair_nonneg (compact_div hw)
  have hd := dot_self_nonneg w
  have ha := S.mean_sq_nonneg' (S.field (cur w))
  have h := eq_zero_of_curl_grad (S.against (S.field (cur w)) - κ • dotForm.flip w -
      (c - κ) • newtonLinear (div w))
    (C := 3 * (C * S.mean (S.field (cur w) ^ 2) + κ^2 * dot w w +
      (c - κ)^2 * newtonPair (div w) (div w))) (by positivity) (fun v hv => ?_) (fun h hh => ?_)
    (fun g hg => ?_) hu
  · rw [h1] at h
    linarith only [h]
  · rw [h1]
    refine (sq_add_le _ _ _).trans ?_
    have h2 := hb (S.field (cur w)) v hv
    rw [against_apply] at h2
    have h3 := mul_le_mul_of_nonneg_left (dot_sq_le v w) (sq_nonneg κ)
    have h4 := mul_le_mul_of_nonneg_left (newtonPair_div_sq_le hv (compact_div hw))
      (sq_nonneg (c - κ))
    rw [mul_pow, mul_pow]
    linarith only [h2, h3, h4]
  · rw [h1, S.transverse h w hh hw, newtonPair_div_curl]
    ring
  · have h2 := against_grad (S := S) hg (v := cur w) (fun a => by
      cases a with
      | none => exact HasCompactSupport.zero
      | some i => exact hw i) 0
    simp only [zero_add, pow_one, pow_zero, S.mean_one, Nat.cast_one, one_mul, mul_one,
      against_apply] at h2
    rw [h1, h2, newtonPair_div_grad, dot_grad]
    simp only [variation, cur_some, cur_none, zero_apply, mul_zero, MeasureTheory.integral_zero,
      add_zero]
    rw [dot_grad]
    ring

/-- The covariance of a current and a spin. -/
theorem pair_spin (hq : ∀ h, Compact h → ∀ f : RealTest, HasCompactSupport (⇑f) →
      S.mean (S.field (cur (curl h)) * S.field (spin f)) = 0) {u : Fin 3 → RealTest}
    (hu : Compact u) {f : RealTest} (hf : HasCompactSupport (⇑f)) :
    S.mean (S.field (cur u) * S.field (spin f)) = -m * newtonPair (div u) f := by
  obtain ⟨C, hC, hb⟩ := exists_against_bound S
  have h1 (v : Fin 3 → RealTest) : (S.against (S.field (spin f)) - (-m) • newtonLinear f) v =
      S.mean (S.field (cur v) * S.field (spin f)) - -m * newtonPair (div v) f := rfl
  have hn := newtonPair_nonneg hf
  have ha := S.mean_sq_nonneg' (S.field (spin f))
  have h := eq_zero_of_curl_grad (S.against (S.field (spin f)) - (-m) • newtonLinear f)
    (C := 3 * (C * S.mean (S.field (spin f) ^ 2) + m^2 * newtonPair f f)) (by positivity)
    (fun v hv => ?_) (fun h hh => ?_) (fun g hg => ?_) hu
  · rw [h1] at h
    linarith only [h]
  · rw [h1]
    have h5 := sq_add_le (S.mean (S.field (cur v) * S.field (spin f)))
      (-m * newtonPair (div v) f) 0
    rw [sub_zero] at h5
    refine h5.trans ?_
    have h2 := hb (S.field (spin f)) v hv
    rw [against_apply] at h2
    have h4 := mul_le_mul_of_nonneg_left (newtonPair_div_sq_le hv hf) (sq_nonneg m)
    rw [mul_pow, neg_sq]
    linarith only [h2, h4]
  · rw [h1, hq h hh f hf, newtonPair_div_curl]
    ring
  · have h2 := against_grad (S := S) hg (v := spin f) (fun a => by
      cases a with
      | none => simpa only [spin_none] using hf
      | some i =>
        rw [spin_some]
        exact HasCompactSupport.zero) 0
    simp only [zero_add, pow_one, pow_zero, S.mean_one, Nat.cast_one, one_mul, mul_one,
      against_apply] at h2
    rw [h1, h2, newtonPair_div_grad]
    simp only [variation, spin_some, spin_none]
    have h3 : dot (grad g) (fun _ => (0 : RealTest)) = 0 := by simp [dot]
    rw [h3]
    ring

end System

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end

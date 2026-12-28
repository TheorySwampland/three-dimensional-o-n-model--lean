module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Sphere
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The average of a continuous field over a sphere

If all narrow caps around radius r give the same pairing, the sphere
average is this number up to the sign of the outward normal. The ball
integral of the radially projected field is the same average.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly

open Critical QFTInfra.Foundation MeasureTheory Filter Set
open OrderedPhase.Newton (Space Sphere angular ballIntegral continuous_angular)
open Insertion (radialPart capSlope radius_ge)
open scoped Topology ContDiff

variable {J : Fin 3 → Point 2 → ℝ} {c : Point 2} {p q r Q δ t : ℝ}

theorem profile_deriv_nonpos (h : p < q) (t : ℝ) : deriv (profile p q) t ≤ 0 :=
  (profile_antitone h).deriv_nonpos

theorem profile_deriv_zero (h : p < q) (ht : t < p ∨ q < t) : deriv (profile p q) t = 0 := by
  rcases ht with ht | ht
  · have he : profile p q =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [eventually_lt_nhds ht] with s hs
      exact profile_one h hs.le
    rw [he.deriv_eq, deriv_const]
  · have he : profile p q =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      exact profile_zero h hs.le
    rw [he.deriv_eq, deriv_const]

/-- All caps between the radii r − δ and r + δ have the same pairing. -/
def HasCaps (J : Fin 3 → Point 2 → ℝ) (c : Point 2) (r δ Q : ℝ) : Prop :=
  ∀ p q : ℝ, (r - δ) ^ 2 ≤ p → p < q → q ≤ (r + δ) ^ 2 →
    (∫ x, ∑ i, capSlope (profile p q) i (x - c) * J i x) = Q

private theorem average_le (hJ : ∀ i, Continuous (J i)) (hδ : 0 < δ) (hr : δ < r)
    (h : HasCaps J c r δ Q) : r * angular (radialPart J c) r + Q ≤ 0 := by
  let Ψ (s : ℝ) : ℝ := s * angular (radialPart J c) s
  have hΨ : Continuous Ψ :=
    continuous_id.mul (continuous_angular (radialPart_continuous hJ c))
  by_contra! hp
  let m := (Ψ r + Q) / 2
  have hm : 0 < m := half_pos hp
  obtain ⟨η, hη, hn⟩ := Metric.continuousAt_iff.mp (hΨ.continuousAt (x := r)) m hm
  let e := min η δ / 2
  have he : 0 < e := half_pos (lt_min hη hδ)
  have heη : e < η := (half_lt_self (lt_min hη hδ)).trans_le (min_le_left _ _)
  have heδ : e < δ := (half_lt_self (lt_min hη hδ)).trans_le (min_le_right _ _)
  let p := (r - e) ^ 2
  let q := (r + e) ^ 2
  have hpq : p < q := by
    simp only [p, q]
    nlinarith
  let θ := profile p q
  have hθ : ContDiff ℝ 1 θ := (profile_smooth p q).of_le (by exact_mod_cast le_top)
  let ψ : ℝ → ℝ := fun s => θ (s ^ 2)
  have hψ : ContDiff ℝ 1 ψ := hθ.comp (contDiff_id.pow 2)
  have hψ' (s : ℝ) : deriv ψ s = deriv θ (s ^ 2) * (2 * s) := by
    have h := (hθ.differentiable one_ne_zero (s ^ 2)).hasDerivAt.comp s (hasDerivAt_pow 2 s)
    refine (HasDerivAt.congr_deriv (f := ψ) h ?_).deriv
    norm_num
  have hψc : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(r + e)) (b := r + e)) fun s hs => ?_
    by_contra hn
    refine hs (profile_zero hpq ?_)
    have h₁ : r + e < |s| := by
      by_contra h
      exact hn (abs_le.mp (not_lt.mp h))
    simp only [q]
    rw [← sq_abs s]
    exact pow_le_pow_left₀ (by linarith) h₁.le 2
  have hd : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
  have hi (f : ℝ → ℝ) (hf : Continuous f) : IntegrableOn (fun s => deriv ψ s * f s) (Ioi 0) :=
    ((hd.mul hf).integrable_of_hasCompactSupport hψc.deriv.mul_right).integrableOn
  have hone : (∫ s in Ioi (0 : ℝ), deriv ψ s) = -1 := by
    rw [hψc.integral_Ioi_deriv_eq hψ]
    have h₀ : ψ 0 = 1 := profile_one hpq (by
      rw [zero_pow two_ne_zero]
      exact sq_nonneg _)
    rw [h₀]
  have hQ : (∫ s in Ioi (0 : ℝ), deriv ψ s * Ψ s) = Q := by
    have hc := h p q (pow_le_pow_left₀ (by linarith) (by linarith) 2) hpq
      (pow_le_pow_left₀ (by linarith) (by linarith) 2)
    rw [cap_integral hJ c hθ (T := q) fun t ht => profile_zero hpq ht] at hc
    rw [← hc]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ => by
      simp only [hψ', Ψ]
  have hle : (∫ s in Ioi (0 : ℝ), deriv ψ s * (Ψ s + Q)) ≤ ∫ s in Ioi (0 : ℝ), deriv ψ s * m := by
    refine setIntegral_mono_on (hi _ (hΨ.add continuous_const)) (hi _ continuous_const)
      measurableSet_Ioi fun s hs => ?_
    have hs₀ : 0 < s := hs
    by_cases hz : deriv ψ s = 0
    · rw [hz, zero_mul, zero_mul]
    · have hθs : deriv θ (s ^ 2) ≠ 0 := fun h0 => hz (by rw [hψ', h0, zero_mul])
      have h₁ : p ≤ s ^ 2 := not_lt.mp fun h0 => hθs (profile_deriv_zero hpq (.inl h0))
      have h₂ : s ^ 2 ≤ q := not_lt.mp fun h0 => hθs (profile_deriv_zero hpq (.inr h0))
      have h₃ : r - e ≤ s := le_of_sq_le_sq h₁ hs₀.le
      have h₄ : s ≤ r + e := le_of_sq_le_sq h₂ (by linarith)
      have hb : |Ψ s - Ψ r| < m := by
        rw [← Real.dist_eq]
        refine hn ?_
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
      have hneg : deriv ψ s ≤ 0 := by
        rw [hψ']
        exact mul_nonpos_of_nonpos_of_nonneg (profile_deriv_nonpos hpq _) (by linarith)
      refine mul_le_mul_of_nonpos_left ?_ hneg
      have h₅ := (abs_lt.mp hb).1
      have h₆ : 2 * m = Ψ r + Q := by simp only [m]; ring
      linarith
  have hsum : (∫ s in Ioi (0 : ℝ), deriv ψ s * (Ψ s + Q)) = 0 := by
    simp only [mul_add]
    rw [integral_add (hi _ hΨ) (hi _ continuous_const), integral_mul_const, hQ, hone]
    ring
  rw [hsum, integral_mul_const, hone] at hle
  linarith

/-- The common value of the caps is minus the outward flux. -/
theorem average_eq (hJ : ∀ i, Continuous (J i)) (hδ : 0 < δ) (hr : δ < r)
    (h : HasCaps J c r δ Q) : r * angular (radialPart J c) r = -Q := by
  have hn : HasCaps (fun i x => -J i x) c r δ (-Q) := fun p q h₁ h₂ h₃ => by
    simp only [mul_neg, Finset.sum_neg_distrib, integral_neg, h p q h₁ h₂ h₃]
  have h₁ := average_le hJ hδ hr h
  have h₂ := average_le (J := fun i x => -J i x) (fun i => (hJ i).neg) hδ hr hn
  have he : angular (radialPart (fun i x => -J i x) c) r = -angular (radialPart J c) r := by
    rw [angular, angular, ← integral_neg]
    refine integral_congr_ae (.of_forall fun w => ?_)
    simp only [radialPart, mul_neg, Finset.sum_neg_distrib]
  rw [he] at h₂
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly
end

module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic.Quadratic

/-! From the fourth harmonic on one torus to the difference of two coordinate
squares on two independent tori. The comparison is uniform in the volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic

open MeasureTheory PhaseDiagram
open LeeYang (mean)
open Large.Angle (mean_action action_eq_exchange)
open Large.Charge (rotateLayer mean_rotated)

variable {N : ℕ+} {a b : Fin N} {β : ℝ} {T : Type} [AddCommGroup T] [Fintype T]
  {p : Site →+ T}

theorem mean_pair_action (β : ℝ) (p : Site →+ T)
    {F : (T → Spin N) × (T → Spin N) → ℝ} (hF : Continuous F) :
    let μ := (torusLaw N β p).toMeasure
    (∫ s, F s ∂μ.prod μ) =
      mean (Large.action β p) (fun σ => mean (Large.action β p) (fun τ => F (σ, τ))) := by
  dsimp only
  rw [integral_prod F (hF.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [mean_action]

theorem pair_rotated (β : ℝ) (p : Site →+ T) (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (F : (T → Spin N) → (T → Spin N) → ℝ) :
    let H := Large.action (N := N) β p
    mean H (fun σ => mean H fun τ => F (fun i => rotateSpin U (σ i))
      (fun i => rotateSpin U (τ i))) = mean H (fun σ => mean H (F σ)) := by
  let R := rotateLayer (fun _ : T => U)
  change mean _ (fun σ => mean _ fun τ => F (R σ) (R τ)) = _
  rw [← mean_rotated β p U (fun σ => mean (Large.action β p) (F σ))]
  exact congrArg (mean _) (funext fun σ => mean_rotated β p U (F (R σ)))

omit [AddCommGroup T] in
theorem continuous_pair_sum {F : Spin N → ℝ} (hF : Continuous F) :
    Continuous fun z : (T → Spin N) × (T → Spin N) => ∑ x, F (z.1 x) * F (z.2 x) := by
  have h (x : T) : Continuous fun σ : T → Spin N => F (σ x) := hF.comp (continuous_apply x)
  exact continuous_finsetSum _ fun x _ =>
    ((h x).comp continuous_fst).mul ((h x).comp continuous_snd)

theorem exp_coupled_le (β : ℝ) (p : Site →+ T) (hab : a ≠ b) (t : ℝ) :
    let H := Large.action (N := N) β p
    mean H (fun σ => mean H fun τ => Real.exp (t * ∑ x, coupled a b (σ x) (τ x))) ≤
      mean H (fun σ => mean H fun τ =>
        Real.exp (2 * t * ∑ x, second a b (σ x) * second a b (τ x))) := by
  let μ := (torusLaw N β p).toMeasure
  let H := Large.action (N := N) β p
  let A (F : Spin N → ℝ) (z : (T → Spin N) × (T → Spin N)) := t * ∑ x, F (z.1 x) * F (z.2 x)
  let B (F : Spin N → ℝ) (σ τ : T → Spin N) :=
    Real.exp (2 * t * ∑ x, F (σ x) * F (τ x))
  have hc {F : Spin N → ℝ} (hF : Continuous F) : Continuous (A F) :=
    (continuous_pair_sum hF).const_mul _
  have he {F : Spin N → ℝ} (hF : Continuous F) :
      (∫ z, Real.exp (2 * A F z) ∂μ.prod μ) = mean H (fun σ => mean H (B F σ)) := by
    rw [mean_pair_action β p (((hc hF).const_mul 2).rexp)]
    simp only [A, B, mul_assoc]
    rfl
  have hr := pair_rotated β p (eighth hab) (B (second a b))
  simp only [B, second_eighth] at hr
  have h := integral_exp_add_le (μ := μ.prod μ) (hc (continuous_second a b))
    (hc (continuous_imaginary a b)) (he (continuous_second a b)).le
    ((he (continuous_imaginary a b)).trans hr).le
  have hA : Continuous fun z => Real.exp (A (second a b) z + A (imaginary a b) z) :=
    ((hc (continuous_second a b)).add (hc (continuous_imaginary a b))).rexp
  rw [mean_pair_action β p hA] at h
  simpa only [A, B, H, coupled_eq, Finset.sum_add_distrib, mul_add] using h

/-- A single real overlap controls the fourth harmonic, including both signs
of the original field. -/
theorem exp_fourth_torus (hβ : 0 ≤ β) (p : Site →+ T) (hab : a ≠ b) (t : ℝ) :
    let H := Large.action (N := N) β p
    mean H (fun σ => Real.exp (t * ∑ x, fourth a b (σ x))) ≤
      mean H (fun σ => mean H (fun τ =>
        Real.exp (512 * |t| * ∑ x, second a b (σ x) * second a b (τ x)))) := by
  have h := exp_fourth_le (u := Prod.fst) (v := Large.target p) (J := fun _ => β)
    hab (fun _ => hβ) t
  rw [← action_eq_exchange] at h
  refine h.trans ?_
  rw [show (512 : ℝ) * |t| = 2 * (256 * |t|) by ring]
  exact exp_coupled_le β p hab _

theorem pair_pos (β : ℝ) (p : Site →+ T) {F : Spin N → ℝ} (hF : Continuous F) (t : ℝ) :
    let H := Large.action (N := N) β p
    0 < mean H (fun σ => mean H (fun τ => Real.exp (t * ∑ x, F (σ x) * F (τ x)))) := by
  have hc := ((continuous_pair_sum (T := T) hF).const_mul t).rexp
  exact (integral_exp_pos (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).trans_eq
    (mean_pair_action β p hc)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic
end

module

public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Tilt

/-! A column inside a graph whose other spins are fixed to the axis. The bound of
the rotated column applies to the pinned mean of an imaginary rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit

open MeasureTheory PhaseDiagram
open LeeYang hiding source
open FixedCenter.Large.Charge hiding act
open FixedCenter.Large.Cylinder (total total_eq total_zero source sink integral_curry edge edge_zero)
open LayerBridge.Capacity (exchange)
open Slab (act continuous_act pinned pinnedMean continuous_joinSpins)
open scoped InnerProductSpace

section Graph

variable {I E P B E' : Type} [Fintype I] [Fintype E] [Fintype P] [Fintype B] [Fintype E'] {N : ℕ+}
  {i j : Fin N} {u v : E → I} {J : E → ℝ} {h : I → ℝ} {u' v' : E' → B} {n : ℕ}
  {e : (Fin (n + 1) × B) ⊕ P ≃ I} {ι : (Fin (n + 1) × E') ⊕ (Fin n × B) → E} {β r A q : ℝ}
  {a : E → ℝ}

/-- The pinned mean of the rotation of a column. -/
theorem pinnedMean_column_le (hij : i ≠ j) (hβ : 0 ≤ β)
    (hι : IsInside e u v (source u' n) (sink v' n) ι) (hJ : ∀ f, 0 ≤ J f) (hh : ∀ x, 0 ≤ h x)
    (hJι : ∀ b, J (ι b) = β) (ha : ∀ f, f ∉ Set.range ι → a f = 0)
    (haι : ∀ b, a (ι b) = steps E' B n r b)
    (hV : ∀ x, |bondPotential N β u' v' x| ≤ A) (hA : β * Fintype.card B ≤ A)
    (hq : Real.log (stripLevel (N := N) hij β r u' v') ≤
      Real.log (stripLevel (N := N) hij β 0 u' v') + q) :
    pinnedMean e i (act i u v J h) (fun σ => (Complex.exp
      (FixedCenter.Large.twist u v J i j a σ)).re) ≤
        Real.exp (2 * ∑ x, (load e u v J ι x + h (e (.inl x))) + 9 * A + n * q) := by
  let w (x : Fin (n + 1) × B) : ℝ := load e u v J ι x + h (e (.inl x))
  have hw (x) : 0 ≤ w x := add_nonneg (load_nonneg hJ x) (hh _)
  obtain ⟨C, hC⟩ := exists_total_pinned (i := i) (j := j) hι J h
  have e1 : J ∘ ι = fun _ => β := funext hJι
  have e2 : a ∘ ι = steps E' B n r := funext haι
  have e3 : (fun _ : E => (0:ℝ)) ∘ ι = steps E' B n 0 := by
    funext b
    cases b <;> rfl
  have hr := hC a ha
  have h0 := hC (fun _ => 0) fun _ _ => rfl
  rw [e1, e2] at hr
  rw [e1, e3] at h0
  have hs (a : E → ℝ) (σ : I → Spin N) : Complex.exp (FixedCenter.Large.twist u v J i j a σ) *
      (Real.exp (act i u v J h σ) : ℂ) =
        Complex.exp (total i j u v J a σ + (projection h i σ : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, total_eq, act]
    congr 1
    push_cast
    ring
  have hv (r : ℝ) (a : E → ℝ) (hr : ∀ ζ, total i j u v J a (pinned e i ζ) +
      (projection h i (pinned e i ζ) : ℂ) = total i j (source u' n) (sink v' n) (fun _ => β)
        (steps E' B n r) ζ + ((∑ x, w x * (ζ x).val i + C : ℝ) : ℂ)) :
      (∫ ζ, Complex.exp (total i j u v J a (pinned e i ζ) + (projection h i (pinned e i ζ) : ℂ))
        ∂prior (Fin (n + 1) × B) N) =
          (Real.exp C : ℂ) * columnValue hij β r u' v' (rowPotential i w) n := by
    rw [← integral_column hij, ← integral_const_mul]
    refine congrArg _ (funext fun ζ => ?_)
    rw [hr, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hc : Continuous fun ζ : Fin (n + 1) × B → Spin N => pinned e i ζ :=
    (continuous_joinSpins e).comp (continuous_const.prodMk continuous_id)
  have hnum : (∫ ζ, (Complex.exp (FixedCenter.Large.twist u v J i j a (pinned e i ζ))).re *
      Real.exp (act i u v J h (pinned e i ζ)) ∂prior (Fin (n + 1) × B) N) =
        ((Real.exp C : ℂ) * columnValue hij β r u' v' (rowPotential i w) n).re := by
    rw [← hv r a hr]
    have hi : Continuous fun ζ : Fin (n + 1) × B → Spin N => Complex.exp (total i j u v J a
        (pinned e i ζ) + (projection h i (pinned e i ζ) : ℂ)) := by
      simp only [← hs]
      exact ((FixedCenter.Large.Plane.continuous_twist _).comp hc).cexp.mul
        (Complex.continuous_ofReal.comp ((continuous_act _ _ _ _ _).comp hc).rexp)
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun ζ => ?_)) (integral_re
      (hi.integrable_of_hasCompactSupport (.of_compactSpace _)))
    dsimp only
    rw [← hs]
    exact (Complex.re_mul_ofReal _ _).symm
  have hden : (∫ ζ, Real.exp (act i u v J h (pinned e i ζ)) ∂prior (Fin (n + 1) × B) N) =
      Real.exp C * columnWeight β u' v' (rowPotential i w) n := by
    have h1 := hv 0 (fun _ => 0) h0
    rw [columnValue_zero] at h1
    have h2 (ζ : Fin (n + 1) × B → Spin N) : Complex.exp (total i j u v J (fun _ => 0)
        (pinned e i ζ) + (projection h i (pinned e i ζ) : ℂ)) =
          ((Real.exp (act i u v J h (pinned e i ζ)) : ℝ) : ℂ) := by
      rw [total_zero, ← Complex.ofReal_add, ← Complex.ofReal_exp]
      rfl
    simp only [h2] at h1
    rw [integral_complex_ofReal] at h1
    exact_mod_cast h1
  have hp : 0 < ∫ ζ, Real.exp (act i u v J h (pinned e i ζ)) ∂prior (Fin (n + 1) × B) N :=
    integral_exp_pos ((((continuous_act _ _ _ _ _).comp hc).rexp).integrable_of_hasCompactSupport
      (.of_compactSpace _))
  change _ / _ ≤ _
  rw [div_le_iff₀ hp, hnum, hden]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos C).le, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos C).le
  have h1 := columnValue_le (n := n) (u := u') (v := v') hij hβ hV hA
    (fun k x => abs_rowPotential_le (i := i) hw k x) hq
  rwa [sum_rowField] at h1

end Graph

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit
end

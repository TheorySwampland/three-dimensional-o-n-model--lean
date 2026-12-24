module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Box
import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Variation

/-! Weighted moments of the unit spins as functions of the lengths, and
polynomials of half the squared lengths, uniform-phase-diagram/arm/radial.md,
lines 39–54. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection

variable {I E P : Type} [Fintype I] [Fintype E] [Fintype P] {N : ℕ+} {a b : Fin N}

/-- A polynomial of the halves of the squared lengths. -/
def val : MvPolynomial P ℝ →ₐ[ℝ] C(P → ℝ, ℝ) :=
  aeval fun p => ⟨fun t => t p ^ 2 / 2, ((continuous_apply p).pow 2).div_const 2⟩

omit [Fintype P] in
theorem val_apply (φ : MvPolynomial P ℝ) (t : P → ℝ) : val φ t = eval (fun p => t p ^ 2 / 2) φ := by
  induction φ using MvPolynomial.induction_on with
  | C c =>
    rw [eval_C, val, aeval_C]
    rfl
  | add p q hp hq => rw [map_add, map_add, ContinuousMap.add_apply, hp, hq]
  | mul_X p x hp =>
    rw [map_mul, map_mul, ContinuousMap.mul_apply, hp, eval_X, val, aeval_X]
    rfl

omit [Fintype P] in
/-- The derivative in one length. -/
theorem hasDerivAt_val [DecidableEq P] (φ : MvPolynomial P ℝ) (t : P → ℝ) (p : P) (r : ℝ) :
    HasDerivAt (fun r => val φ (Function.update t p r))
      (r * val (pderiv p φ) (Function.update t p r)) r := by
  simp only [val_apply]
  have hx (q : P) : HasDerivAt (fun r => Function.update t p r q ^ 2 / 2)
      (if q = p then r else 0) r := by
    by_cases h : q = p
    · subst h
      simp only [Function.update_self, ite_true]
      exact ((hasDerivAt_pow 2 r).div_const 2).congr_deriv (by norm_num)
    · simp only [Function.update_of_ne h, h, ite_false]
      exact hasDerivAt_const r _
  refine (MvPolynomial.induction_on φ (motive := fun φ => HasDerivAt
    (fun r => eval (fun q => Function.update t p r q ^ 2 / 2) φ)
      (r * eval (fun q => Function.update t p r q ^ 2 / 2) (pderiv p φ)) r) ?_ ?_ ?_)
  · intro c
    simpa using hasDerivAt_const r c
  · intro f g hf hg
    simp only [map_add, mul_add]
    exact hf.add hg
  · intro f q hf
    simp only [map_mul, eval_X, Derivation.leibniz, map_add, smul_eq_mul, pderiv_X]
    refine (hf.fun_mul (hx q)).congr_deriv ?_
    by_cases h : q = p
    · subst h
      simp
      ring
    · simp [h]
      ring

namespace Frame

variable (M : Frame I E P)

theorem ev_action (a : Fin N) (t : P → ℝ) (σ : I ⊕ P → Spin N) :
    ev (M.action a t) σ = ev (M.action a 0) σ + ∑ p, t p * ev (M.lean a p) σ := by
  rw [action_eq, ev_add, ev_sum]
  simp only [ev_mul, ev_C]

theorem continuous_action (a : Fin N) :
    Continuous fun x : (P → ℝ) × (I ⊕ P → Spin N) => ev (M.action a x.1) x.2 := by
  refine Continuous.congr (f := fun x : (P → ℝ) × (I ⊕ P → Spin N) => ev (M.action a 0) x.2 +
    ∑ p, x.1 p * ev (M.lean a p) x.2) ?_ fun x => (M.ev_action a x.1 x.2).symm
  refine ((continuous_ev _).comp continuous_snd).add (continuous_finsetSum _ fun p _ => ?_)
  exact ((continuous_apply p).comp continuous_fst).mul ((continuous_ev _).comp continuous_snd)

/-- The weighted integral of a polynomial of the spins as a function of the lengths. -/
def moment (a : Fin N) (q : Poly (I ⊕ P) N) : C(P → ℝ, ℝ) where
  toFun t := total (M.action a t) q
  continuous_toFun := by
    have h := continuous_parametric_integral_of_continuous
      (μ := prior (I ⊕ P) N) (f := fun t σ => ev q σ * Real.exp (ev (M.action a t) σ))
      (((continuous_ev q).comp continuous_snd).mul (M.continuous_action a).rexp) isCompact_univ
    rw [Measure.restrict_univ] at h
    exact h

theorem moment_apply (a : Fin N) (q : Poly (I ⊕ P) N) (t : P → ℝ) :
    M.moment a q t = total (M.action a t) q := rfl

theorem moment_add (a : Fin N) (q r : Poly (I ⊕ P) N) :
    M.moment a (q + r) = M.moment a q + M.moment a r :=
  ContinuousMap.ext fun _ => total_add _ _ _

theorem moment_sub (a : Fin N) (q r : Poly (I ⊕ P) N) :
    M.moment a (q - r) = M.moment a q - M.moment a r :=
  ContinuousMap.ext fun _ => total_sub _ _ _

theorem moment_C_mul (a : Fin N) (c : ℝ) (q : Poly (I ⊕ P) N) :
    M.moment a (C c * q) = c • M.moment a q :=
  ContinuousMap.ext fun _ => total_C_mul _ _ _

variable [DecidableEq P]

theorem hasDerivAt_moment (a : Fin N) (q : Poly (I ⊕ P) N) (t : P → ℝ) (p : P) (r : ℝ) :
    HasDerivAt (fun r => M.moment a q (Function.update t p r))
      (M.moment a (q * M.lean a p) (Function.update t p r)) r := by
  have he (r : ℝ) (σ : I ⊕ P → Spin N) : ev (M.action a (Function.update t p r)) σ =
      ev (M.action a (Function.update t p 0)) σ + r * ev (M.lean a p) σ := by
    rw [action_update, ev_add, ev_mul, ev_C]
  have h := Infrared.hasDerivAt_integral_compact (μ := prior (I ⊕ P) N)
    (fun r σ => ev q σ * Real.exp (ev (M.action a (Function.update t p 0)) σ + r * ev (M.lean a p) σ))
    (fun r σ => ev q σ * (Real.exp (ev (M.action a (Function.update t p 0)) σ +
      r * ev (M.lean a p) σ) * ev (M.lean a p) σ))
    (fun r => (continuous_ev q).mul (((continuous_ev _).add
      (continuous_const.mul (continuous_ev _))).rexp))
    (((continuous_ev q).comp continuous_snd).mul
      (((((continuous_ev _).comp continuous_snd).add
        (continuous_fst.mul ((continuous_ev _).comp continuous_snd))).rexp).mul
          ((continuous_ev _).comp continuous_snd)))
    (fun r σ => by
      have h1 : HasDerivAt (fun r : ℝ => ev (M.action a (Function.update t p 0)) σ +
          r * ev (M.lean a p) σ) (ev (M.lean a p) σ) r :=
        (((hasDerivAt_id' r).mul_const _).const_add _).congr_deriv (one_mul _)
      exact h1.exp.const_mul _) r
  have hf : (fun r => M.moment a q (Function.update t p r)) = fun r => ∫ σ, ev q σ *
      Real.exp (ev (M.action a (Function.update t p 0)) σ + r * ev (M.lean a p) σ)
        ∂prior (I ⊕ P) N :=
    funext fun r => integral_congr_ae (ae_of_all _ fun σ => by dsimp only; rw [he r σ])
  rw [hf]
  refine h.congr_deriv (integral_congr_ae (ae_of_all _ fun σ => ?_))
  dsimp only
  rw [ev_mul, he r σ]
  ring

end Frame


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end

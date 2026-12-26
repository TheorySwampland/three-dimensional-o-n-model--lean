module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Target.Result

/-! Conversion of the two angular moment estimates to the scalar log
tests used by the observation bounds. The same constant works even when
the penalty chosen for the exceptional set is increased. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Target

open MeasureTheory
open Split (law base base_weight plus mass)
open Closure (p)
open Passage (logTest)
open Change (Moment)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {d : V → ℝ} {D : ℝ}

theorem moment_iff (hn : Network u v J D) (hd : Split.Box d) (y : E → ℝ) (L B : ℝ) :
    Moment (law d (base u v J d)) (Amplify.price u v J y d L) B ↔
      logTest u v J y d L ≤ B := by
  have h := base_weight u v J d
  have := h.prob hd
  have hi := h.integrable hd (Amplify.continuous_price hn y d L).rexp.continuousOn
  rw [logTest, Real.log_le_iff_le_exp (integral_exp_pos hi)]
  exact ⟨Moment.integral_le, Moment.of_integral hi⟩

theorem tests (D : ℝ) : ∃ CL : ℝ, 0 < CL ∧
    ∀ {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
      (P : Outer.Table N V E) {d : V → ℝ} {t L : ℝ} (l : ℕ),
      Network P.u P.v P.J D → Split.Box d → 0 < t → CL - Real.log t ≤ L →
      let y := fun e => 2^l * P.s e
      let M := P.angular (Prism.raised P.s l) d
      logTest P.u P.v P.J y d L ≤ M + t * Fintype.card V ∧
      logTest P.u P.v P.J (fun e => 2*y e) d L ≤ M + t * Fintype.card V := by
  obtain ⟨CL, hCL, hm⟩ := Amplify.price_moments D Closure.p_gt
  refine ⟨CL, hCL, ?_⟩
  intro N V E _ _ _ P d t L l hn hd ht hL y M
  obtain ⟨ha,hb⟩ := hm hn hd y ht hL
  have hp : M / p + t * Fintype.card V ≤ M + t * Fintype.card V := by
    have h0 : 0 ≤ M := P.angular_nonneg _ hd
    exact add_le_add (div_le_self h0 Closure.p_gt.le) le_rfl
  exact ⟨(moment_iff hn hd y L _).mp (ha.mono hp),
    (moment_iff hn hd _ L _).mp (hb.mono hp)⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Target
end

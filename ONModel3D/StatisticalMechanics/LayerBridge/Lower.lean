module

public import ONModel3D.StatisticalMechanics.LayerBridge.Trial
public import ONModel3D.StatisticalMechanics.LayerBridge.Power
import ONModel3D.StatisticalMechanics.LayerBridge.Jensen
import Mathlib.Tactic.Ring

/-! Jensen's lower bound on the middle segment, ising-ii/lateral.md,
lines 68–74, using the stationary transition of the finite section. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open MeasureTheory Prism LayerChain

variable {N : ℕ+} (D : Stack N) (hβ : 0 ≤ D.β)

theorem meanLog_evolve (f : C(D.Row, ℝ)) (hf : ∀ x, 0 < f x) :
    increment D hβ + meanLog D f ≤ meanLog D ((spin N D.B hβ).evolve f) := by
  let A := spin N D.B hβ
  have hl := f.continuous.log (fun x => (hf x).ne')
  let H : C(D.Row × D.Row, ℝ) := ⟨fun p => stepLog D hβ p + Real.log (f p.2),
    (stepLog D hβ).continuous.add (hl.comp continuous_snd)⟩
  have he (x : D.Row) : 0 < A.evolve f x :=
    A.positive_integral ((A.T x).continuous.mul f.continuous)
      (fun y => mul_pos (A.T_pos x y) (hf y))
  have hb (x : D.Row) : D.advance H x ≤ Real.log (A.evolve f x) := by
    rw [D.advance_apply]
    simp_rw [mul_comm (H _)]
    exact log_evolve_ge A D.transition D.transition_pos D.integral_transition f hf x
  calc
    _ = ∫ x, D.advance H x * D.marginal x ∂reference N D.B := by
      rw [integral_advance, ← integral_row_log D 1 hf, increment]
      exact (integral_add (((stepLog D hβ).continuous.comp
          ((D.continuous_row 0).prodMk (D.continuous_row 1))).integrable_of_hasCompactSupport
            (.of_compactSpace _))
          ((hl.comp (D.continuous_row 1)).integrable_of_hasCompactSupport (.of_compactSpace _))).symm
    _ ≤ _ := integral_mono
      (((D.advance H).continuous.mul D.marginal.continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _))
      ((((A.evolve f).continuous.log (fun x => (he x).ne')).mul
        D.marginal.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
      fun x => mul_le_mul_of_nonneg_right (hb x) (D.marginal_pos x).le

private theorem meanLog_pairing (f g : C(D.Row, ℝ)) (hf : ∀ x, 0 < f x)
    (hg : ∀ x, 0 < g x) :
    meanLog D f + meanLog D g - meanLog D D.marginal ≤
      Real.log ((spin N D.B hβ).pairing f g) := by
  have hi (u : C(D.Row, ℝ)) (hu : ∀ x, 0 < u x) :
      Integrable (fun x => Real.log (u x) * D.marginal x) (reference N D.B) :=
    (((u.continuous.log (fun x => (hu x).ne')).mul
      D.marginal.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
  refine le_trans (le_of_eq ?_) (log_integral_ge (reference N D.B) D.marginal (f * g)
    D.marginal_pos (fun x => mul_pos (hf x) (hg x))
    (integral_windowDensity_one (resamplesWindow_of_gibbs D.gibbs D.B)))
  unfold meanLog
  rw [← integral_add (hi f hf) (hi g hg),
    ← integral_sub (f := fun x => Real.log (f x) * D.marginal x + Real.log (g x) * D.marginal x)
      ((hi f hf).add (hi g hg)) (hi D.marginal D.marginal_pos)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ContinuousMap.mul_apply, Real.log_mul (hf x).ne' (hg x).ne']
  ring

theorem power_lower (r m : ℕ) (x y : D.Row) :
    meanLog D (power (spin N D.B hβ) r x) + meanLog D (power (spin N D.B hβ) r y) +
      m * increment D hβ - meanLog D D.marginal ≤
      Real.log (power (spin N D.B hβ) (r + (r + m) + 1) x y) := by
  let A := spin N D.B hβ
  have h : meanLog D (power A r y) + m * increment D hβ ≤
      meanLog D (power A (r + m) y) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_succ r m, power_succ, Nat.cast_succ, add_mul, one_mul, ← add_assoc, add_comm]
      exact (add_le_add_right ih _).trans
        (meanLog_evolve D hβ _ (power_pos A (r + m) y))
  rw [power_add, add_assoc]
  exact (sub_le_sub (add_le_add_right h _) le_rfl).trans
    (meanLog_pairing D hβ _ _ (power_pos A r x) (power_pos A (r + m) y))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end

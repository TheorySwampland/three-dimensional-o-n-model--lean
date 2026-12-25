module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination.Torus
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination.Limit
import Mathlib.Tactic

/-! The predictions of a far window on the tori converge in mean square to the prediction
in the boundary state, tested by a continuous reading of the box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination

open Filter Function MeasureTheory Stiffness Stiffness.Predict LayerBridge.Capacity
open LeeYang (mean)
open Markov (spins vectors)
open Duration (Window push tendsto_state)
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {r : ℕ} {w : Window}
  {e : SpinSpace N}

section Torus

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {p : Site →+ T}

/-- The prediction of a window from the spins of the box on a torus. -/
def torusGuess (β : ℝ) (p : Site →+ T) (r : ℕ) (w : Window) (e : SpinSpace N) :
    ({x // x ∈ box r} → Spin N) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun ζ =>
    guess (link β p) ((box r).image p) (push p w) e (lift p r ζ),
      (continuous_guess _ _ _).comp (continuous_lift p r)⟩

theorem torusGuess_look (hp : Set.InjOn p (box r : Set Site)) (η : T → Spin N) :
    torusGuess β p r w e (look r (extendPeriod p η)) =
      guess (link β p) ((box r).image p) (push p w) e η :=
  given_dependsOn _ _ fun _ ht => lift_look hp η (Finset.mem_coe.mp ht)

/-- The bound of the change of a prediction. -/
def modulus (β : ℝ) (r : ℕ) (w : Window) (d : ℝ) : ℝ :=
  2 * mass w * (Real.exp (2 * (6 * β * ((box r).card * d))) - 1)

theorem abs_torusGuess_le (he : ‖e‖ = 1) (ζ : {x // x ∈ box r} → Spin N) :
    |torusGuess β p r w e ζ| ≤ mass w :=
  (abs_guess_le link_symm _ he _).trans (sum_abs_push_le p w)

theorem abs_torusGuess_sub_le (hβ : 0 ≤ β) (he : ‖e‖ = 1)
    (hp : Set.InjOn p ((box r ∪ w.support : Finset Site) : Set Site)) (hw : ∀ x ∈ w.support, x ∉ box r)
    (ζ ζ' : {x // x ∈ box r} → Spin N) :
    |torusGuess β p r w e ζ - torusGuess β p r w e ζ'| ≤ modulus β r w (dist ζ ζ') := by
  have h1 := abs_guess_sub_le (J := link β p) (S := (box r).image p) (a := push p w) (e := e)
    link_symm (link_nonneg hβ) (B := 6 * β) (fun z => (sum_link z).le) (push_box hp hw) he
    (lift p r ζ) (lift p r ζ')
  have h2 : ∑ z ∈ (box r).image p, ‖(lift p r ζ z).val - (lift p r ζ' z).val‖ ≤
      (box r).card * dist ζ ζ' := by
    refine (Finset.sum_le_card_nsmul _ _ (dist ζ ζ') fun z _ => dist_fill_le ζ ζ' _).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) dist_nonneg
  refine h1.trans ?_
  have h3 : Real.exp (2 * (6 * β * ∑ z ∈ (box r).image p, ‖(lift p r ζ z).val - (lift p r ζ' z).val‖)) ≤
      Real.exp (2 * (6 * β * ((box r).card * dist ζ ζ'))) :=
    Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hβ)
      linarith)
  have h4 : 1 ≤ Real.exp (2 * (6 * β * ∑ z ∈ (box r).image p,
      ‖(lift p r ζ z).val - (lift p r ζ' z).val‖)) :=
    Real.one_le_exp (by positivity)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (sum_abs_push_le p w) zero_le_two) (by linarith)
    (by linarith) (mul_nonneg zero_le_two (mass_nonneg w))

/-- The prediction pairs like the window. -/
theorem integral_torusGuess (hp : Set.InjOn p (box r : Set Site))
    {ψ : ({x // x ∈ box r} → Spin N) → ℝ} (hψ : Continuous ψ) :
    ∫ σ, ψ (look r σ) * torusGuess β p r w e (look r σ) ∂(torusState N β p).toMeasure =
      ∫ σ, ψ (look r σ) * signal w e σ ∂(torusState N β p).toMeasure := by
  have cψ : Continuous fun σ : SpinConfiguration N => ψ (look r σ) := hψ.comp (continuous_look r)
  have cG : Continuous fun σ : SpinConfiguration N => torusGuess β p r w e (look r σ) :=
    (torusGuess β p r w e).continuous.comp (continuous_look r)
  rw [integral_torus (cψ.fun_mul cG),
    integral_torus (cψ.fun_mul (continuous_signal w e))]
  simp only [torusGuess_look hp, ← load_push]
  refine mean_mul_given (cψ.comp (continuous_extendPeriod N p)) (fun η η' h => ?_)
    (continuous_load _ _)
  exact congrArg ψ (funext fun x => h (p x.1) (Finset.mem_coe.mpr (Finset.mem_image_of_mem p x.2)))

end Torus

theorem tendsto_modulus (β : ℝ) (r : ℕ) (w : Window) : Tendsto (modulus β r w) (𝓝 0) (𝓝 0) := by
  have h : Continuous (modulus β r w) := by unfold modulus; fun_prop
  simpa [modulus] using h.tendsto 0

theorem modulus_nonneg (hβ : 0 ≤ β) (r : ℕ) (w : Window) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ modulus β r w d :=
  mul_nonneg (mul_nonneg zero_le_two (mass_nonneg w))
    (sub_nonneg.mpr (Real.one_le_exp (by positivity)))

/-- The mean squares of the predictions converge. -/
theorem tendsto_guess (h : Threshold.BoundaryState β ν) (hw : ∀ x ∈ w.support, x ∉ box r)
    (he : ‖e‖ = 1) {s : ({x // x ∈ box r} → Spin N) → ℝ} (hs : Continuous s) :
    Tendsto (fun k => ∫ σ, s (look r σ) * torusGuess β (dyadicProjection k) r w e (look r σ) ^ 2
      ∂(torusState N β (dyadicProjection k)).toMeasure) atTop
        (𝓝 (∫ σ, s (look r σ) * (ν.toMeasure[signal w e |
          MeasurableSpace.comap (look r) inferInstance]) σ ^ 2 ∂ν.toMeasure)) := by
  classical
  let good (k : ℕ) : Prop :=
    Set.InjOn (dyadicProjection k) ((box r ∪ w.support : Finset Site) : Set Site)
  have hg : ∀ᶠ k in atTop, good k := eventually_injOn_dyadic _
  let m (k : ℕ) : ({x // x ∈ box r} → Spin N) →ᵇ ℝ :=
    if good k then torusGuess β (dyadicProjection k) r w e else 0
  have key := tendsto_square (m := m) (K := mass w) (ω₀ := modulus β r w) (tendsto_state h)
    (continuous_look r) (continuous_signal w e) (fun k ζ => by
      by_cases hk : good k
      · simp only [m, hk, ite_true]
        exact abs_torusGuess_le he ζ
      · simp only [m, hk, ite_false, FunLike.coe_zero, Pi.zero_apply, abs_zero]
        exact mass_nonneg w) (tendsto_modulus β r w) (fun k ζ ζ' => by
      by_cases hk : good k
      · simp only [m, hk, ite_true]
        exact abs_torusGuess_sub_le h.pos.le he hk hw ζ ζ'
      · simp only [m, hk, ite_false, FunLike.coe_zero, Pi.zero_apply, sub_self,
          abs_zero]
        exact modulus_nonneg h.pos.le r w dist_nonneg) (hg.mono fun k hk ψ hψ => by
      simp only [m, hk, ite_true]
      exact integral_torusGuess (hk.mono (Finset.coe_subset.mpr Finset.subset_union_left)) hψ) hs
  refine key.congr' (hg.mono fun k hk => ?_)
  simp only [m, hk, ite_true]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination
end

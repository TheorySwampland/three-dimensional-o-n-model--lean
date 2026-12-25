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

/-- The prediction of a window from the spins of a finite set on a torus. -/
def guessOn (β : ℝ) (p : Site →+ T) (B : Finset Site) (w : Window) (e : SpinSpace N) :
    ({x // x ∈ B} → Spin N) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun ζ =>
    guess (link β p) (B.image p) (push p w) e (liftOn p B ζ),
      (continuous_guess _ _ _).comp (continuous_liftOn p B)⟩

theorem guessOn_look {B : Finset Site} (hp : Set.InjOn p (B : Set Site)) (η : T → Spin N) :
    guessOn β p B w e (lookOn B (extendPeriod p η)) = guess (link β p) (B.image p) (push p w) e η :=
  given_dependsOn _ _ fun _ ht => liftOn_look hp η (Finset.mem_coe.mp ht)

/-- The bound of the change of a prediction. -/
def modulusOn (β : ℝ) (B : Finset Site) (w : Window) (d : ℝ) : ℝ :=
  2 * mass w * (Real.exp (2 * (6 * β * (B.card * d))) - 1)

theorem abs_guessOn_le {B : Finset Site} (he : ‖e‖ = 1) (ζ : {x // x ∈ B} → Spin N) :
    |guessOn β p B w e ζ| ≤ mass w :=
  (abs_guess_le link_symm _ he _).trans (sum_abs_push_le p w)

theorem abs_guessOn_sub_le {B : Finset Site} (hβ : 0 ≤ β) (he : ‖e‖ = 1)
    (hp : Set.InjOn p ((B ∪ w.support : Finset Site) : Set Site)) (hw : ∀ x ∈ w.support, x ∉ B)
    (ζ ζ' : {x // x ∈ B} → Spin N) :
    |guessOn β p B w e ζ - guessOn β p B w e ζ'| ≤ modulusOn β B w (dist ζ ζ') := by
  have h1 := abs_guess_sub_le (J := link β p) (S := B.image p) (a := push p w) (e := e)
    link_symm (link_nonneg hβ) (B := 6 * β) (fun z => (sum_link z).le) (push_off hp hw) he
    (liftOn p B ζ) (liftOn p B ζ')
  have h2 : ∑ z ∈ B.image p, ‖(liftOn p B ζ z).val - (liftOn p B ζ' z).val‖ ≤
      B.card * dist ζ ζ' := by
    refine (Finset.sum_le_card_nsmul _ _ (dist ζ ζ') fun z _ => dist_fillOn_le ζ ζ' _).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) dist_nonneg
  refine h1.trans ?_
  have h3 : Real.exp (2 * (6 * β * ∑ z ∈ B.image p, ‖(liftOn p B ζ z).val - (liftOn p B ζ' z).val‖)) ≤
      Real.exp (2 * (6 * β * (B.card * dist ζ ζ'))) :=
    Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hβ)
      linarith)
  have h4 : 1 ≤ Real.exp (2 * (6 * β * ∑ z ∈ B.image p,
      ‖(liftOn p B ζ z).val - (liftOn p B ζ' z).val‖)) :=
    Real.one_le_exp (by positivity)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (sum_abs_push_le p w) zero_le_two) (by linarith)
    (by linarith) (mul_nonneg zero_le_two (mass_nonneg w))

/-- The prediction pairs like the window. -/
theorem integral_guessOn {B : Finset Site} (hp : Set.InjOn p (B : Set Site))
    {ψ : ({x // x ∈ B} → Spin N) → ℝ} (hψ : Continuous ψ) :
    ∫ σ, ψ (lookOn B σ) * guessOn β p B w e (lookOn B σ) ∂(torusState N β p).toMeasure =
      ∫ σ, ψ (lookOn B σ) * signal w e σ ∂(torusState N β p).toMeasure := by
  have cψ : Continuous fun σ : SpinConfiguration N => ψ (lookOn B σ) := hψ.comp (continuous_lookOn B)
  have cG : Continuous fun σ : SpinConfiguration N => guessOn β p B w e (lookOn B σ) :=
    (guessOn β p B w e).continuous.comp (continuous_lookOn B)
  rw [integral_torus (cψ.fun_mul cG), integral_torus (cψ.fun_mul (continuous_signal w e))]
  simp only [guessOn_look hp, ← load_push]
  refine mean_mul_given (cψ.comp (continuous_extendPeriod N p)) (fun η η' h => ?_)
    (continuous_load _ _)
  exact congrArg ψ (funext fun x => h (p x.1) (Finset.mem_coe.mpr (Finset.mem_image_of_mem p x.2)))

/-- The prediction of a window from the spins of the box on a torus. -/
abbrev torusGuess (β : ℝ) (p : Site →+ T) (r : ℕ) (w : Window) (e : SpinSpace N) :
    ({x // x ∈ box r} → Spin N) →ᵇ ℝ := guessOn β p (box r) w e

theorem torusGuess_look (hp : Set.InjOn p (box r : Set Site)) (η : T → Spin N) :
    torusGuess β p r w e (look r (extendPeriod p η)) =
      guess (link β p) ((box r).image p) (push p w) e η := guessOn_look hp η

/-- The bound of the change of a prediction. -/
abbrev modulus (β : ℝ) (r : ℕ) (w : Window) (d : ℝ) : ℝ := modulusOn β (box r) w d

theorem abs_torusGuess_le (he : ‖e‖ = 1) (ζ : {x // x ∈ box r} → Spin N) :
    |torusGuess β p r w e ζ| ≤ mass w := abs_guessOn_le he ζ

theorem abs_torusGuess_sub_le (hβ : 0 ≤ β) (he : ‖e‖ = 1)
    (hp : Set.InjOn p ((box r ∪ w.support : Finset Site) : Set Site)) (hw : ∀ x ∈ w.support, x ∉ box r)
    (ζ ζ' : {x // x ∈ box r} → Spin N) :
    |torusGuess β p r w e ζ - torusGuess β p r w e ζ'| ≤ modulus β r w (dist ζ ζ') :=
  abs_guessOn_sub_le hβ he hp hw ζ ζ'

/-- The prediction pairs like the window. -/
theorem integral_torusGuess (hp : Set.InjOn p (box r : Set Site))
    {ψ : ({x // x ∈ box r} → Spin N) → ℝ} (hψ : Continuous ψ) :
    ∫ σ, ψ (look r σ) * torusGuess β p r w e (look r σ) ∂(torusState N β p).toMeasure =
      ∫ σ, ψ (look r σ) * signal w e σ ∂(torusState N β p).toMeasure := integral_guessOn hp hψ

end Torus

theorem tendsto_modulusOn (β : ℝ) (B : Finset Site) (w : Window) :
    Tendsto (modulusOn β B w) (𝓝 0) (𝓝 0) := by
  have h : Continuous (modulusOn β B w) := by unfold modulusOn; fun_prop
  simpa [modulusOn] using h.tendsto 0

theorem modulusOn_nonneg (hβ : 0 ≤ β) (B : Finset Site) (w : Window) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ modulusOn β B w d :=
  mul_nonneg (mul_nonneg zero_le_two (mass_nonneg w))
    (sub_nonneg.mpr (Real.one_le_exp (by positivity)))

theorem tendsto_modulus (β : ℝ) (r : ℕ) (w : Window) : Tendsto (modulus β r w) (𝓝 0) (𝓝 0) :=
  tendsto_modulusOn β (box r) w

theorem modulus_nonneg (hβ : 0 ≤ β) (r : ℕ) (w : Window) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ modulus β r w d := modulusOn_nonneg hβ (box r) w hd

/-- The mean squares of the predictions from the spins of a finite set converge. -/
theorem tendsto_guessOn (h : Threshold.BoundaryState β ν) {B : Finset Site}
    (hw : ∀ x ∈ w.support, x ∉ B) (he : ‖e‖ = 1) {s : ({x // x ∈ B} → Spin N) → ℝ}
    (hs : Continuous s) :
    Tendsto (fun k => ∫ σ, s (lookOn B σ) * guessOn β (dyadicProjection k) B w e (lookOn B σ) ^ 2
      ∂(torusState N β (dyadicProjection k)).toMeasure) atTop
        (𝓝 (∫ σ, s (lookOn B σ) * (ν.toMeasure[signal w e |
          MeasurableSpace.comap (lookOn B) inferInstance]) σ ^ 2 ∂ν.toMeasure)) := by
  classical
  let good (k : ℕ) : Prop :=
    Set.InjOn (dyadicProjection k) ((B ∪ w.support : Finset Site) : Set Site)
  have hg : ∀ᶠ k in atTop, good k := eventually_injOn_dyadic _
  let m (k : ℕ) : ({x // x ∈ B} → Spin N) →ᵇ ℝ :=
    if good k then guessOn β (dyadicProjection k) B w e else 0
  have key := tendsto_square (m := m) (K := mass w) (ω₀ := modulusOn β B w) (tendsto_state h)
    (continuous_lookOn B) (continuous_signal w e) (fun k ζ => by
      by_cases hk : good k
      · simp only [m, hk, ite_true]
        exact abs_guessOn_le he ζ
      · simp only [m, hk, ite_false, FunLike.coe_zero, Pi.zero_apply, abs_zero]
        exact mass_nonneg w) (tendsto_modulusOn β B w) (fun k ζ ζ' => by
      by_cases hk : good k
      · simp only [m, hk, ite_true]
        exact abs_guessOn_sub_le h.pos.le he hk hw ζ ζ'
      · simp only [m, hk, ite_false, FunLike.coe_zero, Pi.zero_apply, sub_self,
          abs_zero]
        exact modulusOn_nonneg h.pos.le B w dist_nonneg) (hg.mono fun k hk ψ hψ => by
      simp only [m, hk, ite_true]
      exact integral_guessOn (hk.mono (Finset.coe_subset.mpr Finset.subset_union_left)) hψ) hs
  refine key.congr' (hg.mono fun k hk => ?_)
  simp only [m, hk, ite_true]

/-- The mean squares of the predictions converge. -/
theorem tendsto_guess (h : Threshold.BoundaryState β ν) (hw : ∀ x ∈ w.support, x ∉ box r)
    (he : ‖e‖ = 1) {s : ({x // x ∈ box r} → Spin N) → ℝ} (hs : Continuous s) :
    Tendsto (fun k => ∫ σ, s (look r σ) * torusGuess β (dyadicProjection k) r w e (look r σ) ^ 2
      ∂(torusState N β (dyadicProjection k)).toMeasure) atTop
        (𝓝 (∫ σ, s (look r σ) * (ν.toMeasure[signal w e |
          MeasurableSpace.comap (look r) inferInstance]) σ ^ 2 ∂ν.toMeasure)) :=
  tendsto_guessOn h hw he hs

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination
end

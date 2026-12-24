module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Predict
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
import Mathlib.Tactic

/-! Moments of cube readings in the reference state. All estimates are proved
on fine quotients and pass to the limit,
uniform-phase-diagram/center/angle.md, lines 96–101, and predict.md, lines 57–66. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle

open MeasureTheory Filter PhaseDiagram LeeYang
open LayerBridge.Capacity (exchange)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {m d : ℕ} {F G : (↥(cube m) → Spin N) → ℝ}

theorem integrable_refer (hF : Continuous F) :
    Integrable (fun σ : SpinConfiguration N => F fun y => σ y.val)
      (isotropicState N β).toMeasure :=
  (hF.comp (continuous_window m)).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem refer_mono (hF : Continuous F) (hG : Continuous G) (h : ∀ ω, F ω ≤ G ω) :
    refer N β m F ≤ refer N β m G :=
  integral_mono (integrable_refer hF) (integrable_refer hG) fun _ => h _

theorem refer_add (hF : Continuous F) (hG : Continuous G) :
    refer N β m (fun ω => F ω + G ω) = refer N β m F + refer N β m G :=
  integral_add (integrable_refer hF) (integrable_refer hG)

theorem refer_sub (hF : Continuous F) (hG : Continuous G) :
    refer N β m (fun ω => F ω - G ω) = refer N β m F - refer N β m G :=
  integral_sub (integrable_refer hF) (integrable_refer hG)

theorem refer_mul (c : ℝ) (F : (↥(cube m) → Spin N) → ℝ) :
    refer N β m (fun ω => c * F ω) = c * refer N β m F := integral_const_mul _ _

theorem refer_const (c : ℝ) : refer N β m (fun _ => c) = c := by simp [refer]

theorem refer_sum {A : Type*} (S : Finset A) {F : A → (↥(cube m) → Spin N) → ℝ}
    (hF : ∀ a, Continuous (F a)) :
    refer N β m (fun ω => ∑ a ∈ S, F a ω) = ∑ a ∈ S, refer N β m (F a) :=
  integral_finsetSum _ fun a _ => integrable_refer (hF a)

theorem refer_nonneg (h : ∀ ω, 0 ≤ F ω) : 0 ≤ refer N β m F := integral_nonneg fun _ => h _

/-- The Cauchy–Schwarz inequality in the reference state. -/
theorem refer_mul_sq_le (hF : Continuous F) (hG : Continuous G) :
    (refer N β m fun ω => F ω * G ω)^2 ≤
      refer N β m (fun ω => F ω ^ 2) * refer N β m (fun ω => G ω ^ 2) := by
  have h (t : ℝ) : 0 ≤ refer N β m (fun ω => F ω ^ 2) * (t * t) +
      (2 * refer N β m fun ω => F ω * G ω) * t + refer N β m (fun ω => G ω ^ 2) := by
    have hp := refer_nonneg (N := N) (β := β) (m := m)
      (F := fun ω => (t * t) * F ω ^ 2 + (2 * t) * (F ω * G ω) + G ω ^ 2)
      (fun ω => by nlinarith [sq_nonneg (t * F ω + G ω)])
    have c1 : Continuous fun ω => (t * t) * F ω ^ 2 := continuous_const.mul (hF.pow 2)
    have c2 : Continuous fun ω => (2 * t) * (F ω * G ω) := continuous_const.mul (hF.mul hG)
    have c3 : Continuous fun ω => G ω ^ 2 := hG.pow 2
    rw [refer_add (F := fun ω => (t * t) * F ω ^ 2 + (2 * t) * (F ω * G ω)) (c1.add c2) c3,
      refer_add c1 c2, refer_mul, refer_mul] at hp
    linarith
  have hd := discrim_le_zero h
  rw [discrim] at hd
  nlinarith

/-- A quotient of the lattice whose kernel is divisible by the side length. -/
theorem tendsto_refer (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) (hF : Continuous F) :
    ∃ c : Covering, Tendsto (fun n => mean (action β (c.map n))
      (fun η => F (η ∘ chart (c.map n) m 0))) atTop (𝓝 (refer N β m F)) := by
  let c : Covering := {
    Cell := fun n => Fin 3 → ZMod n.factorial
    group := fun _ => inferInstance
    finite := fun n => by
      have : NeZero n.factorial := ⟨n.factorial_ne_zero⟩
      infer_instance
    map := fun n => {
      toFun := fun x k => ((x k : ℤ) : ZMod n.factorial)
      map_zero' := by funext k; simp
      map_add' := fun x y => by funext k; simp }
    surjective := fun n t => by
      choose x hx using fun k => ZMod.intCast_surjective (t k)
      exact ⟨x, funext hx⟩
    fine := fun q hq => by
      filter_upwards [eventually_ge_atTop q] with n hn x hx k
      have h := congrFun hx k
      have hd : (n.factorial : ℤ) ∣ x k := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
      exact (Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hq hn)).trans hd }
  exact ⟨c, tendsto_mean_cube hβ hz c m hF⟩

/-- An eventual bound on fine quotients holds in the reference state. -/
theorem refer_le (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) (hm : 0 < m)
    (hF : Continuous F) {b : ℝ}
    (h : ∀ (T : Type) [AddCommGroup T] [Fintype T] (p : Site →+ T), Function.Surjective p →
      (∀ x, p x = 0 → ∀ k, (m : ℤ) ∣ x k) →
        mean (action β p) (fun η : T → Spin N => F (η ∘ chart p m 0)) ≤ b) :
    refer N β m F ≤ b := by
  obtain ⟨c, hc⟩ := tendsto_refer hβ hz hF
  refine le_of_tendsto hc ?_
  filter_upwards [c.fine m hm] with n hn
  exact h _ _ (c.surjective n) hn

theorem refer_predict (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) (hm : 0 < m)
    (h : i ≠ j) (hF : Continuous F) : refer N β m (predict β h m F) = refer N β m F := by
  obtain ⟨c, hc⟩ := tendsto_refer (N := N) (β := β) (m := m) hβ hz
    (F := fun ω => predict β h m F ω - F ω) ((continuous_predict h hF).sub hF)
  have h0 : refer N β m (fun ω => predict β h m F ω - F ω) = 0 := by
    refine tendsto_nhds_unique hc (tendsto_const_nhds.congr' ?_)
    filter_upwards [c.fine m hm] with n hn
    have hs := action_steady (β := β) (c.surjective n) hn h (residue (c.map n) m 0) ⟨0, rfl⟩
    have he := mean_cond h (chart (c.map n) m 0 ∘ site m) (continuous_action (N := N) β (c.map n))
      (continuous_exchange (chart (c.map n) m 0 ∘ left m) (chart (c.map n) m 0 ∘ right m) fun _ => β)
      (F := fun σ => F (σ ∘ chart (c.map n) m 0))
      (hF.comp (continuous_pi fun y => continuous_apply _)) hs
    have hp : cond h (chart (c.map n) m 0 ∘ site m)
        (exchange (chart (c.map n) m 0 ∘ left m) (chart (c.map n) m 0 ∘ right m) fun _ => β)
          (fun σ => F (σ ∘ chart (c.map n) m 0)) =
        fun σ : c.Cell n → Spin N => predict β h m F (σ ∘ chart (c.map n) m 0) :=
      funext fun σ => predict_chart (c.surjective n) hn h 0 σ
    rw [hp] at he
    have cc : Continuous fun σ : c.Cell n → Spin N => σ ∘ chart (c.map n) m 0 :=
      continuous_pi fun y => continuous_apply _
    have hd := LayerBridge.Capacity.mean_sub (action (N := N) β (c.map n))
      (F := fun σ => predict β h m F (σ ∘ chart (c.map n) m 0))
      (G := fun σ => F (σ ∘ chart (c.map n) m 0))
      ((continuous_predict h hF).comp cc) (hF.comp cc) (continuous_action β _)
    exact (hd.trans (sub_eq_zero.mpr he)).symm
  rwa [refer_sub (continuous_predict h hF) hF, sub_eq_zero] at h0

/-- A cube current is a current of the whole quotient. -/
theorem current_chart {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T}
    (hp : Function.Surjective p) (hm : ∀ x, p x = 0 → ∀ k, (m : ℤ) ∣ x k)
    (a : ↥(touch m) → ℝ) (x : T) : ∃ b : T × Fin 3 → ℝ,
      (∀ σ : T → Spin N, flow Prod.fst (target p) (fun _ => β) i j b σ =
        current i j β m a (σ ∘ chart p m x)) ∧ (∑ e, β * b e ^ 2) = ∑ e, β * a e ^ 2 := by
  let e (b : ↥(touch m)) : T × Fin 3 := (chart p m x (left m b), b.val.2)
  have he : Function.Injective e := fun a b hab => by
    have h1 := chart_injective m hp hm x (congrArg (fun q : T × Fin 3 => q.1) hab)
    have h2 : a.val.2 = b.val.2 := congrArg (fun q : T × Fin 3 => q.2) hab
    exact Subtype.ext (Prod.ext (congrArg (fun q : ↥(cube m) => q.val) h1) h2)
  have h0 (q : T × Fin 3) (hq : q ∉ Set.range e) : Function.extend e a 0 q = 0 :=
    Function.extend_apply' _ _ _ hq
  refine ⟨Function.extend e a 0, fun σ => ?_, ?_⟩
  · refine (Fintype.sum_of_injective e he _ _ (fun q hq => ?_) fun b => ?_).symm
    · dsimp only
      rw [h0 q hq, mul_zero, zero_mul]
    · dsimp only
      rw [he.extend_apply, ← chart_right]
      rfl
  · refine (Fintype.sum_of_injective e he _ _ (fun q hq => ?_) fun b => ?_).symm
    · rw [h0 q hq, sq, mul_zero, mul_zero]
    · rw [he.extend_apply]

theorem action_eq_exchange {T : Type} [AddCommGroup T] [Fintype T] (β : ℝ) (p : Site →+ T) :
    action (N := N) β p = exchange Prod.fst (target p) fun _ => β :=
  funext fun σ => action_eq_sum β p σ

theorem refer_current_sq_le (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) (hm : 0 < m)
    (h : i ≠ j) (a : ↥(touch m) → ℝ) :
    refer N β m (fun ω => current i j β m a ω ^ 2) ≤ ∑ b, β * a b ^ 2 := by
  refine refer_le hβ hz hm ((continuous_current β m a).pow 2) fun T _ _ p hp hd => ?_
  obtain ⟨b, h1, h2⟩ := current_chart (N := N) (i := i) (j := j) (β := β) hp hd a 0
  rw [action_eq_exchange, ← h2]
  exact le_of_eq_of_le (congrArg _ (funext fun σ => congrArg (· ^ 2) (h1 σ).symm))
    (mean_flow_sq_le h (fun _ => hβ.le) b)

theorem refer_current_fourth_le (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) (hm : 0 < m)
    (h : i ≠ j) (a : ↥(touch m) → ℝ) :
    refer N β m (fun ω => current i j β m a ω ^ 4) ≤ 48 * (∑ b, β * a b ^ 2)^2 := by
  refine refer_le hβ hz hm ((continuous_current β m a).pow 4) fun T _ _ p hp hd => ?_
  obtain ⟨b, h1, h2⟩ := current_chart (N := N) (i := i) (j := j) (β := β) hp hd a 0
  rw [action_eq_exchange, ← h2]
  exact le_of_eq_of_le (congrArg _ (funext fun σ => congrArg (· ^ 4) (h1 σ).symm))
    (mean_flow_fourth_le h (fun _ => hβ.le) b)

theorem refer_predict_sq_le (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) (hm : 0 < m)
    (h : i ≠ j) (hd : 4 ≤ d) (S : Finset ↥(touch m)) (hS : ∀ b ∈ S, d ≤ depth m b.val.1) :
    refer N β m (fun ω => ∑ b ∈ S, predict β h m (edgeCurrent i j β m b) ω ^ 2) ≤
      900 * β^2 * m^2 / d :=
  refer_le hβ hz hm (continuous_finsetSum _ fun b _ =>
    (continuous_predict h (continuous_edgeCurrent b)).pow 2) fun _ _ _ _ hp hk =>
      mean_predict_sq_le hp hk h hβ hd 0 S hS

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle
end

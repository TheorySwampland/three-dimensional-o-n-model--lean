module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Moment
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Screen
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-! The sum of the squared predictions of the inner currents from the exterior
angles, uniform-phase-diagram/center/predict.md, equations (1) and (2). The
density bound for the two groups of angles replaces the mutual information. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle

open MeasureTheory PhaseDiagram LeeYang
open LayerBridge.Capacity (exchange)
open LayerBridge.Twist (graphWeight continuous_graphWeight graphWeight_pos Separates)

variable {N : ℕ+} {i j : Fin N} {I E L : Type} {ι : L → I}

theorem continuous_aim (h : i ≠ j) (σ : I → Spin N) : Continuous (aim h σ) :=
  (continuous_turn h).comp ((continuous_pi fun x =>
    (continuous_apply x).mul continuous_const).prodMk continuous_const)

/-- A steady function of the aimed spins reads no angle of the block. -/
theorem Steady.aim_congr {A : Type*} (h : i ≠ j) (hι : Function.Injective ι)
    {F : (I → Spin N) → A} (hF : Steady h ι F) (σ : I → Spin N) {z w : I → Circle}
    (hz : ∀ x, (∀ l, ι l ≠ x) → z x = w x) : F (aim h σ z) = F (aim h σ w) := by
  have he : aim h σ w = move h ι (fun l => w (ι l) * (z (ι l))⁻¹) (aim h σ z) := by
    simp only [move, aim, turn_mul]
    congr 1
    funext x
    rw [Pi.mul_apply]
    by_cases hx : ∃ l, ι l = x
    · obtain ⟨l, rfl⟩ := hx
      rw [hι.extend_apply, ← mul_assoc, inv_mul_cancel_right]
    · rw [Function.extend_apply' _ _ _ hx, Pi.one_apply, one_mul,
        hz x fun l hl => hx ⟨l, hl⟩]
  rw [he, hF]

variable [Fintype I] [Fintype E] [Fintype L] {u v : E → I} {β R : ℝ} {c : ℕ} {δ : I → ℕ}
  {S : Finset E}

/-- The removed layer separates the inner angles from the exterior ones. -/
theorem average_screen_le (hc : 0 < c)
    (h1 : ∀ e, δ (u e) ≤ δ (v e) + 1) (h2 : ∀ e, δ (v e) ≤ δ (u e) + 1)
    (hS : ∀ e ∈ S, 2 * c + 1 ≤ δ (u e) ∧ 2 * c + 1 ≤ δ (v e))
    (hR : (∑ e, β * (Real.pi / 2 * tent c (δ (u e)) - Real.pi / 2 * tent c (δ (v e)))^2) / 2 ≤ R)
    {A : E → ℝ} (hA : 0 ≤ A) (hAβ : ∀ e, A e ≤ β)
    {x : E → (I → Circle) → ℝ} (hx : ∀ e, Continuous (x e))
    (hd : ∀ e z w, (∀ k, δ k = 0 → z k = w k) → x e z = x e w) :
    LayerBridge.Twist.average (graphWeight u v A) (fun z =>
      Real.exp ((∑ e ∈ S, A e * x e z * XY.im (z (u e) / z (v e))) - ∑ e ∈ S, β * x e z ^ 2 / 2)) ≤
        Real.exp R := by
  classical
  let cut (e : E) : Prop := (δ (u e) = c ∧ δ (v e) = c + 1) ∨ (δ (u e) = c + 1 ∧ δ (v e) = c)
  let B (e : E) := if cut e then 0 else A e
  let T := Finset.univ.filter fun k => δ k = c ∨ δ k = c + 1
  let O := Finset.univ.filter fun k => ¬(δ k = c ∨ δ k = c + 1)
  let Q := Finset.univ.filter fun k => δ k = 0 ∨ 2 * c + 1 ≤ δ k
  let P := Finset.univ.filter fun k => c + 1 ≤ δ k
  have hB0 : 0 ≤ B := fun e => by
    change 0 ≤ if cut e then 0 else A e
    split_ifs
    exacts [le_rfl, hA e]
  have hBA : B ≤ A := fun e => by
    change (if cut e then 0 else A e) ≤ A e
    split_ifs
    exacts [hA e, le_rfl]
  have hs : Separates u v A B Q O T := {
    observed := fun k hk => by
      simp only [Q, O, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      omega
    disjoint := by
      rw [Finset.disjoint_left]
      intro k hk ht
      simp only [T, O, Finset.mem_filter, Finset.mem_univ, true_and] at hk ht
      exact hk ht
    nonneg := hB0
    le := hBA
    inside := fun e _ => by
      simp only [T, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(em _).symm, (em _).symm⟩
    outside := fun e he => by
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at he
      refine ite_eq_right fun hcut => ?_
      rcases hcut with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases he with he | he <;> omega }
  let F (z : I → Circle) := Real.exp ((∑ e ∈ S, A e * x e z * XY.im (z (u e) / z (v e))) -
    ∑ e ∈ S, β * x e z ^ 2 / 2)
  have hcF : Continuous F := by
    refine (Continuous.sub (continuous_finsetSum _ fun e _ => ?_)
      (continuous_finsetSum _ fun e _ => ?_)).rexp
    · exact (continuous_const.mul (hx e)).mul
        (XY.continuous_im.comp ((continuous_apply (u e)).div' (continuous_apply (v e))))
    · exact (continuous_const.mul ((hx e).pow 2)).div_const _
  have hdF (z w : I → Circle) (hz : ∀ k ∈ Q, z k = w k) : F z = F w := by
    have hq {k : I} (hk : δ k = 0 ∨ 2 * c + 1 ≤ δ k) : z k = w k :=
      hz k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
    have hxe (e : E) : x e z = x e w := hd e z w fun k hk => hq (Or.inl hk)
    simp only [F, hxe]
    congr 2
    refine Finset.sum_congr rfl fun e he => ?_
    rw [hq (Or.inr (hS e he).1), hq (Or.inr (hS e he).2)]
  have hm := hs.average_le (F := F) (R := R) (fun k => Real.pi / 2 * tent c (δ k))
    (fun k hk => by
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rcases hk with hk | hk
      · rw [hk, tent_zero, mul_zero]
      · rw [tent_far hk, mul_zero])
    (fun k hk => by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [tent_top hc hk, mul_one])
    (le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_right ((hBA e).trans (hAβ e)) (sq_nonneg _)) zero_le_two) hR)
    hcF (fun _ => (Real.exp_pos _).le) hdF
  refine hm.trans (mul_le_of_le_one_right (Real.exp_pos _).le ?_)
  have hSB (e : E) (he : e ∈ S) : B e = A e := by
    refine ite_eq_right fun hcut => ?_
    have := hS e he
    rcases hcut with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  have hZ : 0 < ∫ z, graphWeight u v B z ∂XY.product I :=
    integral_exp_pos ((continuous_graphWeight u v _).integrable_of_hasCompactSupport
      (.of_compactSpace _))
  have hl := integral_screen_le (u := u) (v := v) (A := B) P hB0 (fun e he => by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      have hn : ¬cut e := fun hcut => he (ite_eq_left hcut)
      simp only [cut, not_or, not_and_or] at hn
      have := h1 e
      have := h2 e
      omega) S (fun e he => by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      have := hS e he
      omega) hx (fun e z w hz => hd e z w fun k hk => hz k (by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      omega)) (β := β) fun e => (hBA e).trans (hAβ e)
  rw [LayerBridge.Twist.average, div_le_one hZ]
  refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun z => ?_))) hl
  simp only [F]
  congr 3
  exact Finset.sum_congr rfl fun e he => by rw [hSB e he]

/-- The squared predictions are bounded by the energy of a quarter turn. -/
theorem mean_prediction_le (h : i ≠ j) (hι : Function.Injective ι) (hβ : 0 < β) (hc : 0 < c)
    (h1 : ∀ e, δ (u e) ≤ δ (v e) + 1) (h2 : ∀ e, δ (v e) ≤ δ (u e) + 1)
    (h0 : ∀ x, (∀ l, ι l ≠ x) → δ x = 0)
    (hS : ∀ e ∈ S, 2 * c + 1 ≤ δ (u e) ∧ 2 * c + 1 ≤ δ (v e))
    (hR : (∑ e, β * (Real.pi / 2 * tent c (δ (u e)) - Real.pi / 2 * tent c (δ (v e)))^2) / 2 ≤ R)
    {A : (I → Spin N) → ℝ} (hA : Continuous A)
    (hs : Steady h ι fun σ => exchange u v (fun _ => β) σ - A σ) :
    mean (exchange (N := N) u v fun _ => β) (fun σ => ∑ e ∈ S,
      (cond h ι A (fun σ => β * wedge i j (σ (u e)) (σ (v e))) σ)^2) ≤ 2 * β * R := by
  let H := exchange (N := N) u v fun _ => β
  let w (e : E) (σ : I → Spin N) := β * wedge i j (σ (u e)) (σ (v e))
  let X (e : E) := cond h ι A (w e)
  have cH : Continuous H := continuous_exchange u v _
  have cw (e : E) : Continuous (w e) := continuous_const.mul
    ((continuous_wedge i j).comp (f := fun σ : I → Spin N => (σ (u e), σ (v e)))
      ((continuous_apply (u e)).prodMk (continuous_apply (v e))))
  have cX (e : E) : Continuous (X e) := continuous_cond h ι hA (cw e)
  have sX (e : E) : Steady h ι (X e) := cond_steady h ι A (w e)
  let g (σ : I → Spin N) := (∑ e ∈ S, X e σ / β * w e σ) - ∑ e ∈ S, X e σ ^ 2 / (2 * β)
  have cg : Continuous g := (continuous_finsetSum _ fun e _ => ((cX e).div_const β).mul (cw e)).sub
    (continuous_finsetSum _ fun e _ => ((cX e).pow 2).div_const _)
  have cq : Continuous fun σ => ∑ e ∈ S, X e σ ^ 2 := continuous_finsetSum _ fun e _ => (cX e).pow 2
  have upper : mean H (fun σ => Real.exp (g σ)) ≤ Real.exp R := by
    rw [← mean_cond h (id : I → I) cH cH cg.rexp fun y σ => by simp]
    refine (mean_mono' cH (continuous_cond h _ cH cg.rexp) continuous_const
      fun σ => ?_).trans_eq (mean_const' cH _)
    rw [cond_all_eq]
    let x (e : E) (z : I → Circle) := -(X e (aim h σ z) / β)
    refine le_of_eq_of_le ?_ (average_screen_le (u := u) (v := v) (S := S) (x := x)
      (A := strength u v (fun _ => β) i j σ) hc h1 h2 hS hR
      (strength_nonneg u v (fun _ => hβ.le) σ) (strength_le u v h (fun _ => hβ.le) σ)
      (fun e => (((cX e).comp (continuous_aim h σ)).div_const _).neg)
      fun e z z' hz => ?_)
    · refine congrArg _ (funext fun z => ?_)
      simp only [g, x, w, wedge_aim, strength]
      congr 2
      · refine Finset.sum_congr rfl fun e _ => ?_
        field_simp
      · refine Finset.sum_congr rfl fun e _ => ?_
        field_simp
    · simp only [x]
      rw [(sX e).aim_congr h hι σ fun k hk => hz k (h0 k hk)]
  have lower : Real.exp (mean H (fun σ => ∑ e ∈ S, X e σ ^ 2) / (2 * β)) ≤
      mean H (fun σ => Real.exp (g σ)) := by
    have hgc (σ : I → Spin N) : cond h ι A g σ = (∑ e ∈ S, X e σ ^ 2) / (2 * β) := by
      have hp (y : L → Circle) : g (move h ι y σ) =
          (∑ e ∈ S, X e σ / β * w e (move h ι y σ)) - ∑ e ∈ S, X e σ ^ 2 / (2 * β) := by
        simp only [g, sX _ y σ]
      have hi (e : E) := integrable_cond h ι hA (cw e) σ
      have := orbitLaw_probability h ι hA σ
      rw [cond_eq]
      simp only [hp]
      rw [integral_sub (integrable_finsetSum _ fun e _ => (hi e).const_mul _) (integrable_const _),
        integral_finsetSum _ fun e _ => (hi e).const_mul _, integral_const, probReal_univ, one_smul]
      simp only [integral_const_mul, ← cond_eq]
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      change X e σ / β * X e σ - _ = _
      field_simp
      ring
    rw [← mean_cond h ι cH hA cg.rexp hs]
    have hj : mean H (fun σ => Real.exp ((∑ e ∈ S, X e σ ^ 2) / (2 * β))) ≤
        mean H (cond h ι A fun σ => Real.exp (g σ)) := by
      refine mean_mono' cH (cq.div_const _).rexp (continuous_cond h ι hA cg.rexp) fun σ => ?_
      rw [← hgc]
      exact exp_cond_le h ι hA cg σ
    refine le_trans ?_ hj
    have := graphLaw_probability cH
    rw [mean_eq_integral, mean_eq_integral, ← integral_div]
    exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ => Set.mem_univ _)
      ((cq.div_const _).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((cq.div_const _).rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  have hf := Real.exp_le_exp.mp (lower.trans upper)
  rw [div_le_iff₀ (by positivity)] at hf
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle
end

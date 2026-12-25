module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Value

/-! Insertion of one component: the unnormalized mean of `ξ a c * G` is the sum over
the chains from `a` of the derivative of `G` at their ends, traceaxis/active.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path

open Filter MeasureTheory
open FixedCenter.Large (Response.scale)
open Length (pole)
open LeeYang (prior)
open scoped InnerProductSpace
open QuantumFieldTheory.SpinField.NonGaussian

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+}

/-- The derivative in one component. -/
def slot (G : Field I N → ℂ) (a : I) (c : Fin N) (ξ : Field I N) : ℂ :=
  fderiv ℝ G ξ (Pi.single a (pole c))

theorem continuous_slot {G : Field I N → ℂ} (hG : ContDiff ℝ 1 G) (a : I) (c : Fin N) :
    Continuous (slot G a c) := (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const

omit [Fintype I] in
theorem jump_sum (g : Bridge.Graph I E) (a : I) (φ : I → ℝ) (hI : Fintype I) :
    ∑ d, g.jump a d * φ d = ∑ e, g.coupling e / 2 *
      ((if g.right e = a then φ (g.left e) else 0) + (if g.left e = a then φ (g.right e) else 0)) := by
  have h (d : I) : g.jump a d * φ d = ∑ w : XY.Current.Arrow E,
      if g.head w = d then (if g.tail w = a then XY.Current.rate g.coupling w * φ d else 0) else 0 := by
    rw [Bridge.Graph.jump, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h1 : g.tail w = a <;> by_cases h2 : g.head w = d <;> simp [h1, h2]
  rw [Finset.sum_congr rfl fun d _ => h d, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]
  simp only [Bridge.Graph.tail, Bridge.Graph.head, XY.Current.rate, Bool.false_eq_true, ite_true,
    ite_false]
  split_ifs <;> ring

theorem fderiv_action (g : Bridge.Graph I E) (a : I) (c : Fin N) (ξ : Field I N) :
    fderiv ℝ (action g) ξ (Pi.single a (pole c)) = 2 * ∑ d, g.jump a d * ξ d c := by
  have hp (x : I) : HasFDerivAt (fun ξ : Field I N => ξ x)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => SpinSpace N) x) ξ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => SpinSpace N) x).hasFDerivAt
  have h : HasFDerivAt (action g) (∑ e, g.coupling e •
      ((fderivInnerCLM ℝ (ξ (g.left e), ξ (g.right e))).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => SpinSpace N) (g.left e)).prod
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => SpinSpace N) (g.right e))))) ξ :=
    HasFDerivAt.fun_sum fun e _ => ((hp (g.left e)).inner ℝ (hp (g.right e))).const_mul _
  rw [h.fderiv, jump_sum g a (fun d => ξ d c) inferInstance, Finset.mul_sum, sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hi (x : SpinSpace N) : ⟪x, pole c⟫_ℝ = x c := by
    simp [pole, EuclideanSpace.inner_single_right]
  have hj (x : SpinSpace N) : ⟪pole c, x⟫_ℝ = x c := by
    simp [pole, EuclideanSpace.inner_single_left]
  have hs (y : I) : (Pi.single a (pole c) : Field I N) y = if y = a then pole c else 0 := by
    by_cases hy : y = a
    · subst hy; simp
    · simp [hy]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.proj_apply, fderivInnerCLM_apply, hs, smul_eq_mul]
  split_ifs <;> simp [hi, hj] <;> ring

theorem jacobian_update (N : ℕ+) (q : I → ℝ) (a : I) (t : ℝ) :
    jacobian N (Function.update q a t) =
      t ^ (half N - 1) * ∏ x ∈ Finset.univ.erase a, q x ^ (half N - 1) := by
  rw [jacobian, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]

omit [Fintype I] in
theorem spread_update (q : I → ℝ) (a : I) (t : ℝ) (σ : I → Spin N) :
    spread' (Function.update q a t) σ =
      Response.scale (Function.update (fun x => √(q x)) a √t) σ := by
  funext x
  by_cases hx : x = a
  · subst hx; simp [spread', Response.scale]
  · simp [spread', Response.scale, hx]

/-- The insertion of one component as an integral over the squared radius. -/
theorem value_radial (hN : 2 ≤ N.val) (g : Bridge.Graph I E) {G : Field I N → ℂ}
    (hG : ContDiff ℝ 1 G) (a : I) (c : Fin N) {q : I → ℝ} (hq : Inside q) :
    value g (fun ξ => (ξ a c : ℂ) * G ξ) q =
      ∫ t in Set.Ioo 0 (q a), (value g (fun ξ => 1 / 2 * slot G a c ξ) (Function.update q a t) +
        ∑ d, (g.jump a d : ℂ) * value g (fun ξ => (ξ d c : ℂ) * G ξ) (Function.update q a t)) := by
  let H (ξ : Field I N) : ℂ := G ξ * Complex.exp (action g ξ)
  have hA : ContDiff ℝ 1 fun ξ : Field I N => (action g ξ : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_action g)
  have hH : ContDiff ℝ 1 H := hG.mul hA.cexp
  have hD (ξ : Field I N) : fderiv ℝ H ξ (Pi.single a (pole c)) =
      (slot G a c ξ + 2 * ∑ d, (g.jump a d : ℂ) * ((ξ d c : ℂ) * G ξ)) *
        Complex.exp (action g ξ) := by
    have h1 := ((hG.differentiable one_ne_zero) ξ).hasFDerivAt
    have h2 := (Complex.ofRealCLM.hasFDerivAt (x := action g ξ)).comp ξ
      (((contDiff_action g).differentiable one_ne_zero) ξ).hasFDerivAt
    have h3 : HasFDerivAt H _ ξ := h1.mul h2.cexp
    rw [h3.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, fderiv_action,
      Complex.ofRealCLM_apply, smul_eq_mul, Function.comp_apply, slot]
    have hs : ∑ d, (g.jump a d : ℂ) * ((ξ d c : ℂ) * G ξ) =
        (∑ d, (g.jump a d : ℂ) * (ξ d c : ℂ)) * G ξ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun d _ => by ring
    rw [hs]
    push_cast
    ring
  let r : I → ℝ := fun x => √(q x)
  let K : ℂ := ((∏ x ∈ Finset.univ.erase a, q x ^ (half N - 1) : ℝ) : ℂ)
  have hr : Function.update r a √(q a) = r := Function.update_eq_self a r
  have hpow : (q a ^ (half N - 1)) * √(q a) = √(q a) ^ (N.val - 1) := by
    rcases (hq.1 a).eq_or_lt with h | h
    · rw [← show (0 : ℝ) = q a from h]
      simp [show N.val - 1 ≠ 0 by omega]
    · have h' : 0 < q a := h
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h'.le, ← Real.rpow_add h',
        Nat.cast_sub (by omega), half]
      congr 1
      push_cast
      ring
  have hu : Continuous fun p : ℝ × (I → Spin N) => Response.scale (Function.update r a p.1) p.2 :=
    FixedCenter.Large.Response.continuous_scale.comp
      ((continuous_const.update a continuous_fst).prodMk continuous_snd)
  have hP : Continuous fun s : ℝ => ∫ σ, fderiv ℝ H (Response.scale (Function.update r a s) σ)
      (Pi.single a (pole c)) ∂prior I N := by
    have h := continuous_parametric_integral_of_continuous (μ := prior I N)
      (f := fun s σ => fderiv ℝ H (Response.scale (Function.update r a s) σ) (Pi.single a (pole c)))
      (((hH.continuous_fderiv one_ne_zero).comp hu).clm_apply continuous_const) isCompact_univ
    simpa only [Measure.restrict_univ] using h
  have hflux := flux_complex hN hH r a c √(q a)
  rw [integral_root hN hP (hq.1 a), hr] at hflux
  have hl : value g (fun ξ => (ξ a c : ℂ) * G ξ) q = K * (((√(q a) ^ (N.val - 1) : ℝ) : ℂ) *
      ∫ σ, ((σ a).val c : ℂ) * H (Response.scale r σ) ∂prior I N) := by
    rw [value, show jacobian N q = q a ^ (half N - 1) * ∏ x ∈ Finset.univ.erase a, q x ^ (half N - 1)
      by simpa using jacobian_update N q a (q a), ← hpow]
    have hc : ∫ σ, (((spread' q σ) a c : ℝ) : ℂ) * G (spread' q σ) *
          Complex.exp (action g (spread' q σ)) ∂prior I N =
        (√(q a) : ℂ) * ∫ σ, ((σ a).val c : ℂ) * H (Response.scale r σ) ∂prior I N := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
      simp only [H, spread', Response.scale, r, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    rw [hc]
    simp only [K]
    push_cast
    ring
  rw [hl, hflux, intervalIntegral.integral_of_le (show (0 : ℝ) ≤ q a from hq.1 a), integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  have hi {F : (I → Spin N) → ℂ} (hF : Continuous F) : Integrable F (prior I N) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsp : Continuous fun σ : I → Spin N => spread' (Function.update q a t) σ :=
    continuous_spread.comp (continuous_const.prodMk continuous_id)
  have hexp : Continuous fun σ : I → Spin N =>
      Complex.exp (action g (spread' (Function.update q a t) σ)) := hA.continuous.cexp.comp hsp
  have hco (d : I) : Continuous fun ξ : Field I N => ((ξ d c : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) c).continuous.comp
      (continuous_apply d))
  have hint : ∫ σ, fderiv ℝ H (Response.scale (Function.update r a √t) σ) (Pi.single a (pole c))
      ∂prior I N = 2 * ((∫ σ, 1 / 2 * slot G a c (spread' (Function.update q a t) σ) *
          Complex.exp (action g (spread' (Function.update q a t) σ)) ∂prior I N) +
        ∑ d, (g.jump a d : ℂ) * ∫ σ, ((spread' (Function.update q a t) σ d c : ℝ) : ℂ) *
          G (spread' (Function.update q a t) σ) *
          Complex.exp (action g (spread' (Function.update q a t) σ)) ∂prior I N) := by
    have i1 (d : I) : Integrable (fun σ : I → Spin N => (g.jump a d : ℂ) *
        (((spread' (Function.update q a t) σ d c : ℝ) : ℂ) *
          G (spread' (Function.update q a t) σ) *
          Complex.exp (action g (spread' (Function.update q a t) σ)))) (prior I N) :=
      hi (continuous_const.mul ((((hco d).comp hsp).mul (hG.continuous.comp hsp)).mul hexp))
    have i2 : Integrable (fun σ : I → Spin N => 1 / 2 *
        slot G a c (spread' (Function.update q a t) σ) *
          Complex.exp (action g (spread' (Function.update q a t) σ))) (prior I N) :=
      hi ((continuous_const.mul ((continuous_slot hG a c).comp hsp)).mul hexp)
    simp only [← integral_const_mul (g.jump a _ : ℂ)]
    rw [← integral_finsetSum _ fun d _ => i1 d,
      ← integral_add i2 (integrable_finsetSum _ fun d _ => i1 d), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    beta_reduce
    rw [hD, ← spread_update]
    have hs : ∑ d, (g.jump a d : ℂ) * (((spread' (Function.update q a t) σ d c : ℝ) : ℂ) *
        G (spread' (Function.update q a t) σ) *
          Complex.exp (action g (spread' (Function.update q a t) σ))) =
        (∑ d, (g.jump a d : ℂ) * (((spread' (Function.update q a t) σ d c : ℝ) : ℂ) *
          G (spread' (Function.update q a t) σ))) *
          Complex.exp (action g (spread' (Function.update q a t) σ)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun d _ => by ring
    rw [hs]
    ring
  rw [hint]
  simp only [value, jacobian_update, K]
  push_cast
  simp only [Finset.mul_sum, mul_add]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun d _ => by ring

omit [DecidableEq I] in
theorem good_component (hN : 2 ≤ N.val) (g : Bridge.Graph I E) {G : Field I N → ℂ}
    (hG : ContDiff ℝ 1 G) (a : I) (c : Fin N) :
    Good (value g fun ξ => (ξ a c : ℂ) * G ξ) :=
  good_value hN g ((Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) c).continuous.comp
    (continuous_apply a))).mul hG.continuous)

/-- The insertion identity. -/
theorem insert_eq (hN : 2 ≤ N.val) (g : Bridge.Graph I E) {G : Field I N → ℂ}
    (hG : ContDiff ℝ 1 G) (a : I) (c : Fin N) {q : I → ℝ} (hq : Inside q) :
    value g (fun ξ => (ξ a c : ℂ) * G ξ) q =
      ∑ b, carry g a b (value g fun ξ => 1 / 2 * slot G b c ξ) q := by
  have hT (b : I) : Good (value g fun ξ => 1 / 2 * slot G b c ξ) :=
    good_value hN g (continuous_const.mul (continuous_slot hG b c))
  refine solve g (F := fun a => value g fun ξ => (ξ a c : ℂ) * G ξ)
    (fun a => good_component hN g hG a c) hT (fun a q hq => ?_) a hq
  have hs : Good fun q => ∑ d, (g.jump a d : ℂ) * value g (fun ξ => (ξ d c : ℂ) * G ξ) q :=
    Good.sum _ fun d => (good_component hN g hG d c).smul _
  rw [value_radial hN g hG a c hq, ← rest_eq a hq ((hT a).add hs), rest_add a (hT a) hs]
  refine congrArg _ ((carry_sum _ _ a a (fun d => (good_component hN g hG d c).smul _) q).trans ?_)
  exact Finset.sum_congr rfl fun d _ => rest_smul a _ _ q

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path
end

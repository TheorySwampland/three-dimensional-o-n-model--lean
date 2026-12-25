module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Flux.Decay

/-! The kernel bounds without a normalization of the observables. The constant
is the near price of the family, and for two observables the geometric mean of
their own near prices, reconnect/prefix.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open MeasureTheory ProbabilityTheory QFTInfra QFTInfra.LatticeMaximalCorrelation
open QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction
  (Family Cap Direction Estimate Rate)
open Infrared (step)
open Radial (rad)

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  {ι : Type*} {F G : Configuration S → ℝ} {r d : ℕ} {M K P Q : ℝ}

theorem Far.scale_down {κ : Site → ℝ} {A a : ℝ} (ha : 0 < a) (h : Far (fun x => a * κ x) (a*A) d) :
    Far κ A d where
  nonneg := nonneg_of_mul_nonneg_right h.nonneg ha
  scale := h.scale
  even x := mul_left_cancel₀ ha.ne' (h.even x)
  value x hx := by
    have h1 := h.value x hx
    rw [abs_mul,abs_of_pos ha,mul_div_assoc] at h1
    exact le_of_mul_le_mul_left h1 ha
  curve x k hx := by
    have h1 := h.curve x k hx
    rw [show a * κ (x + step k) - 2 * (a * κ x) + a * κ (x - step k) =
      a * (κ (x + step k) - 2 * κ x + κ (x - step k)) by ring,abs_mul,abs_of_pos ha,
      mul_div_assoc] at h1
    exact le_of_mul_le_mul_left h1 ha

/-- The six reflected squares at distance `d` are at most `P`. -/
def Priced (μ : Measure (Configuration S)) (d : ℕ) (P : ℝ) (F : Configuration S → ℝ) : Prop :=
  ∀ i, (Normal.axis i).reflectedCov μ d F ≤ P ∧ (Normal.axis i).reflectedCov μ (-(d:ℤ)) F ≤ P

theorem Priced.smul (h : Priced μ d P F) (a : ℝ) : Priced μ d (a^2 * P) (a • F) := by
  have he (i : Fin 3) (k : ℤ) : (Normal.axis i).reflectedCov μ k (a • F) =
      a^2 * (Normal.axis i).reflectedCov μ k F := by
    have h1 : (Normal.axis i).reflect k (a • F) = a • (Normal.axis i).reflect k F := rfl
    rw [Normal.reflectedCov,h1,covariance_smul_left,covariance_smul_right,Normal.reflectedCov]
    ring
  intro i
  rw [he,he]
  exact ⟨mul_le_mul_of_nonneg_left (h i).1 (sq_nonneg a),
    mul_le_mul_of_nonneg_left (h i).2 (sq_nonneg a)⟩

theorem lag_smul (a b : ℝ) (F G : Configuration S → ℝ) (x : Site) :
    lag μ (a • F) (b • G) x = a * b * lag μ F G x := by
  rw [lag,shift_smul,covariance_smul_left,covariance_smul_right,lag]
  ring

/-- A common small factor normalizes finitely many observables. -/
theorem exists_family [Fintype ι] [IsProbabilityMeasure μ] (hμ : IsReflectionPositiveState μ)
    {T : ι → Configuration S → ℝ} (hT : ∀ c, IsLocalL2 μ (Metric.closedBall 0 r) (T c)) :
    ∃ a : ℝ, 0 < a ∧ Family μ r (Orbit fun c => a • T c) := by
  have hv : 0 ≤ ∑ c, variance (T c) μ := Finset.sum_nonneg fun c _ => variance_nonneg _ _
  refine ⟨(1 + ∑ c, variance (T c) μ)⁻¹,by positivity,orbit_family hμ (fun c => (hT c).smul _)
    fun c => ?_⟩
  have h1 : variance ((1 + ∑ c, variance (T c) μ)⁻¹ • T c) μ =
      ((1 + ∑ c, variance (T c) μ)⁻¹)^2 * variance (T c) μ := variance_smul _ _ _
  rw [h1]
  set s := ∑ c, variance (T c) μ
  have h2 : variance (T c) μ ≤ s := Finset.single_le_sum (f := fun c => variance (T c) μ)
    (fun c _ => variance_nonneg _ _) (Finset.mem_univ c)
  rw [inv_pow,inv_mul_le_iff₀ (by positivity)]
  nlinarith

variable [IsProbabilityMeasure μ]

theorem far_family [Fintype ι] (hK : 0 < K) (he : Estimate S K) (hμ : IsReflectionPositiveState μ)
    {T : ι → Configuration S → ℝ} (hT : ∀ c, IsLocalL2 μ (Metric.closedBall 0 r) (T c))
    (hd : 0 < d) (hr : 2*r ≤ d) (hP : 0 ≤ P) (hc : ∀ c, Priced μ d P (T c)) {b c : ι}
    (heven : ∀ x, lag μ (T b) (T c) (Function.update x 0 (-x 0)) = lag μ (T b) (T c) x) :
    Far (lag μ (T b) (T c)) (1024 * K * P * d) d := by
  obtain ⟨a,ha,h⟩ := exists_family hμ hT
  have hcap : Cap μ (Orbit fun c => a • T c) d (a^2 * P) :=
    orbit_cap hμ (fun c => ((hT c).smul a).memLp) fun c i => (hc c).smul a i
  have h1 := orbit_far hK he h hd hr (by positivity) hcap (b := b) (c := c) fun x => by
    simp only [lag_smul,heven]
  refine Far.scale_down (a := a*a) (by positivity) ?_
  have h2 : (fun x => a * a * lag μ (T b) (T c) x) = lag μ (a • T b) (a • T c) :=
    funext fun x => (lag_smul a a _ _ x).symm
  rw [h2]
  convert h1 using 1
  ring

/-- The near price decays with the inverse distance. -/
theorem price_decay (he : Estimate S K) (hμ : IsReflectionPositiveState μ)
    (hF : IsLocalL2 μ (Metric.closedBall 0 r) F) (hd : 0 < d) (hr : 2*r ≤ d) (hP : 0 ≤ P)
    (hc : Priced μ d P F) (i : Fin 3) {u : ℤ} (hu : d ≤ u.natAbs) :
    0 ≤ (Normal.axis i).reflectedCov μ u F ∧
      (Normal.axis i).reflectedCov μ u F ≤ K * P * d / u.natAbs := by
  obtain ⟨a,ha,h⟩ := exists_family (ι := Unit) (T := fun _ => F) hμ fun _ => hF
  have hcap : Cap μ (Orbit fun _ : Unit => a • F) d (a^2 * P) :=
    orbit_cap hμ (fun c => (hF.smul a).memLp) fun c i => hc.smul a i
  have h1 := (he h hr hd (by positivity) hcap) u.natAbs hu
  have h2 := h1.translated h (hr.trans hu) (orbit_zero ()) i (u := u) (by
    simp only [Normal.axis_ht,Pi.zero_apply,mul_zero,sub_zero]
    exact (Int.abs_eq_natAbs u).ge)
  have h3 : (Normal.axis i).reflectedCov μ u (a • F) =
      a^2 * (Normal.axis i).reflectedCov μ u F := by
    have h1 : (Normal.axis i).reflect u (a • F) = a • (Normal.axis i).reflect u F := rfl
    rw [Normal.reflectedCov,h1,covariance_smul_left,covariance_smul_right,Normal.reflectedCov]
    ring
  rw [h3] at h2
  have ha2 : 0 < a^2 := by positivity
  refine ⟨nonneg_of_mul_nonneg_right h2.1 ha2,le_of_mul_le_mul_left (h2.2.trans_eq ?_) ha2⟩
  ring

theorem le_geometric {x p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ∀ t : ℝ, 0 < t → x ≤ t * p + t⁻¹ * q) : x ≤ 2 * Real.sqrt (p*q) := by
  rcases hp.eq_or_lt with rfl | hp0
  · rw [zero_mul,Real.sqrt_zero,mul_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := h ((q+1)/ε) (by positivity)
    rw [mul_zero,zero_add,inv_div] at h1
    refine h1.trans ?_
    rw [zero_add,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith
  rcases hq.eq_or_lt with rfl | hq0
  · rw [mul_zero,Real.sqrt_zero,mul_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := h (ε/p) (by positivity)
    rw [mul_zero,add_zero,div_mul_cancel₀ _ hp0.ne'] at h1
    linarith
  have h1 := h (Real.sqrt (q/p)) (by positivity)
  have h2 : Real.sqrt (q/p) * p = Real.sqrt (p*q) := by
    rw [show p*q = (q/p) * p^2 by field_simp,Real.sqrt_mul (by positivity),Real.sqrt_sq hp]
  have h3 : (Real.sqrt (q/p))⁻¹ * q = Real.sqrt (p*q) := by
    rw [← Real.sqrt_inv,inv_div,show p*q = (p/q) * q^2 by field_simp,
      Real.sqrt_mul (by positivity),Real.sqrt_sq hq]
  rw [h2,h3] at h1
  linarith

/-- Two observables, with the geometric mean of the two near prices. -/
theorem far_cross (hK : 0 < K) (he : Estimate S K) (hμ : IsReflectionPositiveState μ)
    (hF : IsLocalL2 μ (Metric.closedBall 0 r) F) (hG : IsLocalL2 μ (Metric.closedBall 0 r) G)
    (hd : 0 < d) (hr : 2*r ≤ d) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hcF : Priced μ d P F)
    (hcG : Priced μ d Q G)
    (heven : ∀ x, lag μ F G (Function.update x 0 (-x 0)) = lag μ F G x) :
    Far (lag μ F G) (2048 * K * Real.sqrt (P*Q) * d) d := by
  have ht (t : ℝ) (h0 : 0 < t) : Far (lag μ F G) (1024 * K * (t * P + t⁻¹ * Q) * d) d := by
    have hs := Real.sqrt_pos.mpr h0
    have hq : Real.sqrt t ^ 2 = t := Real.sq_sqrt h0.le
    let T : Bool → Configuration S → ℝ := fun c =>
      bif c then Real.sqrt t • F else (Real.sqrt t)⁻¹ • G
    have h1 := far_family (T := T) (P := t * P + t⁻¹ * Q) hK he hμ
      (fun c => by cases c; exacts [hG.smul _,hF.smul _]) hd hr (by positivity) (fun c i => by
        have hp1 : 0 ≤ t * P := by positivity
        have hp2 : 0 ≤ t⁻¹ * Q := by positivity
        cases c
        · have h2 := hcG.smul (Real.sqrt t)⁻¹ i
          rw [inv_pow,hq] at h2
          exact ⟨h2.1.trans (by linarith),h2.2.trans (by linarith)⟩
        · have h2 := hcF.smul (Real.sqrt t) i
          rw [hq] at h2
          exact ⟨h2.1.trans (by linarith),h2.2.trans (by linarith)⟩)
      (b := true) (c := false) fun x => by
        change lag μ (Real.sqrt t • F) ((Real.sqrt t)⁻¹ • G) _ =
          lag μ (Real.sqrt t • F) ((Real.sqrt t)⁻¹ • G) x
        rw [lag_smul,lag_smul,heven]
    have h3 : lag μ (T true) (T false) = lag μ F G := by
      funext x
      change lag μ (Real.sqrt t • F) ((Real.sqrt t)⁻¹ • G) x = _
      rw [lag_smul,mul_inv_cancel₀ hs.ne',one_mul]
    rwa [h3] at h1
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hgeo (x b : ℝ) (hb : 0 < b) (h : ∀ t : ℝ, 0 < t → x ≤ 1024 * K * (t * P + t⁻¹ * Q) * d / b) :
      x ≤ 2048 * K * Real.sqrt (P*Q) * d / b := by
    have hc : 0 < 1024 * K * d / b := by positivity
    have h1 := le_geometric (x := x / (1024 * K * d / b)) hP hQ fun t h0 => by
      rw [div_le_iff₀ hc]
      exact (h t h0).trans_eq (by ring)
    rw [div_le_iff₀ hc] at h1
    exact h1.trans_eq (by ring)
  refine ⟨by positivity,hd,heven,fun x hx => ?_,fun x k hx => ?_⟩
  · exact hgeo _ _ (by exact_mod_cast hd.trans_le hx) fun t h0 => (ht t h0).value x hx
  · exact hgeo _ _ (pow_pos (by exact_mod_cast (by omega : 0 < rad x)) 3)
      fun t h0 => (ht t h0).curve x k hx

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end

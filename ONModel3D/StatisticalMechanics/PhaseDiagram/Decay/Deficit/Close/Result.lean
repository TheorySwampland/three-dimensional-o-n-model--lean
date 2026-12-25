module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Close.Field
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Close.Slab
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Axis
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The fourth-order deficit at fast records from the stability of the responses, the last
section of non-gaussianity/positive/active.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Filter MeasureTheory Finset
open QuantumFieldTheory.SpinField.Critical (RealTest)
open Report (Protocol Record Signal Tame Stable)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {φ : RealTest}

/-- The lost event is small for both blocks. -/
theorem lost_le {V Ω : Type} [Fintype V] {K m : ℕ} [MeasurableSpace Ω] {P : Protocol V K}
    {q : V → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Fin 2 → Ω → ℝ}
    {G : Record K → Ω → ℝ} {α : Fin K → Record K → ℝ} {step : V × Fin m ≃ Fin K}
    {Y τ c ε v d C : ℝ} {n : ℕ} (hs : Stable P q μ T G α m step Y τ c (d^12) (n*v) ε)
    (hq : Signal q) (hT : ∀ a, Tame (T a)) (hv : 0 < v) (hd : 0 < d) (hd' : d ≤ 1)
    (hn : (n:ℝ) * d = 1) (hC : 0 ≤ C) (h4 : ∀ a, (∫ ω, T a ω ^ 4 ∂μ) ≤ C * v^4) (a : Fin 2) :
    Real.sqrt (P.total q μ fun ξ ω => (T a ω * (1 - G ξ ω)) ^ 2) +
      n*v * Real.sqrt (P.total q μ fun ξ ω => (1 - G ξ ω) ^ 2) ≤
        v * (Real.sqrt (C+1) + 1) * d^3 := by
  have hr := hq.regular μ
  have hg (ξ : Record K) (ω : Ω) : (1 - G ξ ω)^2 = 1 - G ξ ω := by
    rcases hs.indicator ξ ω with h | h <;> simp [h]
  have hg' (ξ : Record K) (ω : Ω) : 0 ≤ 1 - G ξ ω := (hg ξ ω) ▸ sq_nonneg _
  have t1 (ξ : Record K) : Tame fun ω => 1 - G ξ ω := (Report.tame_const 1).sub (hs.tame ξ)
  have t4 : Tame fun ω => T a ω ^ 4 := by
    have h := ((hT a).mul (hT a)).mul ((hT a).mul (hT a))
    have e : (fun ω => T a ω ^ 4) = fun ω => T a ω * T a ω * (T a ω * T a ω) := by
      funext ω
      ring
    rwa [e]
  have h1 : (P.total q μ fun ξ ω => (1 - G ξ ω) ^ 2) ≤ d^12 := by
    simp only [hg]
    exact hs.lost
  have h2 : (P.total q μ fun ξ ω => (T a ω * (1 - G ξ ω)) ^ 2) ≤ v^2 * (C+1) * d^6 := by
    have p (ξ : Record K) (ω : Ω) : (T a ω * (1 - G ξ ω)) ^ 2 ≤
        d^6/(2*v^2) * T a ω^4 + v^2/(2*d^6) * (1 - G ξ ω) := by
      rw [mul_pow,hg]
      have h0 := hg' ξ ω
      have h5 : 0 ≤ (d^6 * T a ω^2 - v^2)^2 / (2*v^2*d^6) := by positivity
      have h6 : (d^6 * T a ω^2 - v^2)^2 / (2*v^2*d^6) =
          d^6/(2*v^2) * T a ω^4 + v^2/(2*d^6) - T a ω^2 := by
        field_simp
        ring
      rcases hs.indicator ξ ω with h | h
      · rw [h]
        linarith
      · rw [h]
        have : 0 ≤ d^6/(2*v^2) * T a ω^4 := by positivity
        linarith
    refine (P.total_le_total hr (fun ξ => ?_) (fun ξ => ?_) p).trans ?_
    · have h := ((hT a).mul (t1 ξ)).mul ((hT a).mul (t1 ξ))
      simpa only [sq] using h
    · obtain ⟨m₁,B₁,h₁⟩ := (Report.tame_const (d^6/(2*v^2))).mul t4
      obtain ⟨m₂,B₂,h₂⟩ := (Report.tame_const (v^2/(2*d^6))).mul (t1 ξ)
      exact ⟨m₁.add m₂,B₁+B₂,fun ω => (abs_add_le _ _).trans (add_le_add (h₁ ω) (h₂ ω))⟩
    · rw [P.total_add_total hr (fun _ => (Report.tame_const _).mul t4)
        (fun ξ => (Report.tame_const _).mul (t1 ξ)),P.total_const_mul,P.total_const_mul,
        (Report.posterior_holds P q μ hq _ t4).1]
      have k1 := mul_le_mul_of_nonneg_left (h4 a) (by positivity : 0 ≤ d^6/(2*v^2))
      have k2 := mul_le_mul_of_nonneg_left hs.lost (by positivity : 0 ≤ v^2/(2*d^6))
      have k3 : d^6/(2*v^2) * (C*v^4) + v^2/(2*d^6) * d^12 = v^2*(C+1)*d^6/2 := by
        field_simp
      have k4 : 0 ≤ v^2*(C+1)*d^6 := by positivity
      linarith
  have s1 : Real.sqrt (P.total q μ fun ξ ω => (1 - G ξ ω) ^ 2) ≤ d^6 := by
    refine (Real.sqrt_le_sqrt h1).trans_eq ?_
    rw [show d^12 = (d^6)^2 by ring,Real.sqrt_sq (by positivity)]
  have s2 : Real.sqrt (P.total q μ fun ξ ω => (T a ω * (1 - G ξ ω)) ^ 2) ≤
      v * Real.sqrt (C+1) * d^3 := by
    refine (Real.sqrt_le_sqrt h2).trans_eq ?_
    rw [show v^2*(C+1)*d^6 = (v*d^3)^2*(C+1) by ring,Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
    ring
  have s3 := mul_le_mul_of_nonneg_left s1 (by positivity : 0 ≤ (n:ℝ)*v)
  have s4 : (n:ℝ)*v*d^6 = v*d^5 := by
    linear_combination v*d^5*hn
  have s5 : v*d^5 ≤ v*d^3 := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hd.le hd' (by norm_num)) hv.le
  linarith

/-- The numerical choice of the last section. -/
theorem number_le {S b v d n κ θ Cr CA C τ R3 : ℝ} (hS : 0 ≤ S) (hb : 0 < b) (hv : 0 < v)
    (hd : 0 < d) (hd' : d ≤ 1) (hn : n*d = 1) (hκ : 0 < κ) (hθ : 0 < θ) (hτ : 0 ≤ τ)
    (hCA : 0 ≤ CA) (hR : θ*d*R3 ≤ S) (hR3 : 0 ≤ R3) (k1 : 3*CA*Real.sqrt (Cr/θ)*d ≤ κ/4)
    (k2 : d/(θ*κ) ≤ κ/4) (k3 : |C| * n*τ/(θ*κ) ≤ κ/4) :
    3 * (v*CA*d^3 * (S*b*n*Real.sqrt (Cr/θ))) +
      (1/(b*v*(κ/2)) * (R3*b^2*v^2*(C*τ+d^12)) + S/(1/(b*v*(κ/2))))/2 ≤ S*b*v*κ := by
  have hr := Real.sqrt_nonneg (Cr/θ)
  have hn0 : 0 < n := by
    by_contra h
    push Not at h
    nlinarith
  have hSbv : 0 ≤ S*b*v := by positivity
  have a1 : 3 * (v*CA*d^3 * (S*b*n*Real.sqrt (Cr/θ))) ≤ S*b*v*(κ/4) := by
    have e : 3 * (v*CA*d^3 * (S*b*n*Real.sqrt (Cr/θ))) =
        S*b*v*(3*CA*Real.sqrt (Cr/θ)*d*(n*d)*d) := by ring
    rw [e,hn,mul_one]
    refine mul_le_mul_of_nonneg_left ?_ hSbv
    exact (mul_le_of_le_one_right (by positivity) hd').trans k1
  have a2 : R3 ≤ S*n/θ := by
    rw [le_div_iff₀ hθ]
    have := mul_le_mul_of_nonneg_right hR hn0.le
    have e : θ*d*R3*n = R3*θ := by linear_combination θ*R3*hn
    linarith
  have a3 : C*τ+d^12 ≤ |C| * τ+d^2 := add_le_add (mul_le_mul_of_nonneg_right (le_abs_self C) hτ)
    (pow_le_pow_of_le_one hd.le hd' (by norm_num))
  have a4 : 1/(b*v*(κ/2)) * (R3*b^2*v^2*(C*τ+d^12)) ≤ S*b*v*κ := by
    have e : 1/(b*v*(κ/2)) * (R3*b^2*v^2*(C*τ+d^12)) = 2*b*v/κ*(R3*(C*τ+d^12)) := by
      field_simp
    have h0 : 0 ≤ |C| * τ+d^2 := by positivity
    have h1 : R3*(C*τ+d^12) ≤ S*n/θ*(|C| * τ+d^2) :=
      (mul_le_mul_of_nonneg_left a3 hR3).trans (mul_le_mul_of_nonneg_right a2 h0)
    rw [e]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    have e2 : 2*b*v/κ*(S*n/θ*(|C| * τ+d^2)) = 2*(S*b*v)*(|C| * n*τ/(θ*κ) + n*d*(d/(θ*κ))) := by
      field_simp
    rw [e2,hn,one_mul]
    have := mul_le_mul_of_nonneg_left (add_le_add k3 k2) hSbv
    linarith
  have a5 : S/(1/(b*v*(κ/2))) = S*b*v*(κ/2) := by
    field_simp
  rw [a5]
  linarith

/-- The deficit from stable responses. -/
theorem deficit_of_response (h : Setting β ν i j) (h₁ : SourceDeficit i j ν)
    (h₂ : SourcePositive i j ν) (h₃ : SourceMoment i j ν) (h₄ : SourceLower i j ν)
    (h₅ : SourceRow i j ν) (h₆ : Response i j ν) : HasDeficit i j ν := by
  have hN : 2 ≤ N.val := (by norm_num : 2 ≤ 3).trans h.lower
  obtain ⟨a,ha,ha',η₁,hη₁,h₆⟩ := h₆
  obtain ⟨C₄,h₃⟩ := h₃
  let η := min η₁ (1/20)
  have hη : 0 < η := lt_min hη₁ (by norm_num)
  have hη' : η < 1/10 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨η,hη,hη',fun C₀ => ?_⟩
  obtain ⟨φ,hφ,hb,s,hs,hs',c₀,hc₀,R₁,h₄⟩ := h₄ η hη hη' C₀
  obtain ⟨Cr,R₂,h₅⟩ := h₅ η hη hη' C₀
  obtain ⟨c₁,hc₁,h₆⟩ := h₆ η hη (min_le_left _ _) C₀ φ hφ hb s hs hs'
  obtain ⟨n₀,h₆⟩ := h₆ 12
  let C := max C₄ 0
  let CA := Real.sqrt (C+1) + 1
  let κ := c₀*c₁/16
  let θ := s^2/2
  have hC : 0 ≤ C := le_max_right _ _
  have hCA : 0 ≤ CA := by positivity
  have hκ : 0 < κ := by positivity
  have hθ : 0 < θ := by positivity
  have t0 : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have t1 : Tendsto (fun n : ℕ => 3*CA*Real.sqrt (Cr/θ)*(n:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using t0.const_mul (3*CA*Real.sqrt (Cr/θ))
  have t2 : Tendsto (fun n : ℕ => (n:ℝ)⁻¹/(θ*κ)) atTop (𝓝 0) := by
    simpa using t0.div_const (θ*κ)
  have t3 : Tendsto (fun n : ℕ => (n:ℝ)^(-a)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
  obtain ⟨n,k1,k2,k3,hn₀,hn₁⟩ := ((t1.eventually_le_const (by positivity : 0 < κ/4)).and
    ((t2.eventually_le_const (by positivity : 0 < κ/4)).and
      ((t3.eventually_le_const hs).and
        ((eventually_ge_atTop n₀).and (eventually_ge_atTop 2))))).exists
  obtain ⟨Cn,h₆⟩ := h₆ n hn₀
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by norm_num : 1 ≤ 2).trans hn₁
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn₁
  have hn : (0:ℝ) < n := by linarith
  let d := (n:ℝ)⁻¹
  have hd : 0 < d := inv_pos.mpr hn
  have hd' : d ≤ 1/2 := by
    simpa [d] using inv_anti₀ two_pos hn2
  have hnd : (n:ℝ)*d = 1 := mul_inv_cancel₀ hn.ne'
  let w := (n:ℝ)^(-a)
  have hw : 0 < w := Real.rpow_pos_of_pos hn _
  have hw' : w ≤ 1 := k3.trans hs'
  have hwd : d ≤ w := by
    rw [show d = (n:ℝ)^(-1:ℝ) from (Real.rpow_neg_one _).symm]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  let τ := min 1 (κ/4*(θ*κ)/((|Cn|+1)*n))
  have hτ : 0 < τ := lt_min one_pos (by positivity)
  have k4 : |Cn| * n*τ/(θ*κ) ≤ κ/4 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := (le_div_iff₀ (by positivity : 0 < (|Cn|+1)*n)).mp (min_le_right 1
      (κ/4*(θ*κ)/((|Cn|+1)*n)))
    have h2 : 0 ≤ n*τ := by positivity
    change τ*((|Cn|+1)*n) ≤ _ at h1
    linarith
  obtain ⟨R₀,h₆⟩ := h₆ τ hτ (min_le_left _ _)
  have hN' : (3:ℝ) ≤ (N:ℕ) := by exact_mod_cast h.lower
  refine ⟨φ,hφ,c₀^2*c₁*τ*(θ*d)/32/(2*((N:ℝ)-2)),by
    have : (0:ℝ) < (N:ℕ) - 2 := by linarith
    positivity,max (max R₁ R₂) (max R₀ (n+1)),fun p hp hrec => ?_⟩
  have hpR : p < 2^p := Nat.lt_two_pow_self
  set R := 2^p with hRdef
  have r1 : R₁ ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans (hp.trans hpR.le)
  have r2 : R₂ ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans (hp.trans hpR.le)
  have r3 : R₀ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans (hp.trans hpR.le)
  have r4 : n ≤ R := (Nat.le_succ n).trans
    (((le_max_right _ _).trans (le_max_right _ _)).trans (hp.trans hpR.le))
  have hR : 0 < R := by positivity
  have hR' : (0:ℝ) < R := Nat.cast_pos.mpr hR
  obtain ⟨hv,hlow⟩ := h₄ R r1 hrec
  set v := variance φ i ν R
  set b := double i j ν R
  have hbp : 0 < b := Growth.double_pos h.state h.ne R
  let S := slab s w R
  obtain ⟨K,m,P,G,α,step,hS⟩ := h₆ R r3 hrec
  change Protocol ↥S K at P
  change ↥S × Fin m ≃ Fin K at step
  change Stable P (signal i j S) _ _ _ _ _ step _ _ _ _ _ _ at hS
  have hq := signal_amp (i := i) (j := j) hN h.ne S
  have hT := tame_blocks (i := i) (j := j) hφ.compact hR
  have hpos := h₂ φ hφ R hR
  have cTT (ξ : Record K) := cov_nonneg (ν := ν) hN h.ne P (hT 0) (hT 1)
    (fun A w₁ hw₁ hw₂ => (hpos A w₁ hw₁ hw₂).1) K ξ
  have cTq (e : Fin 2) (k : ℕ) (x : ↥S) (ξ : Record K) :
      0 ≤ P.cov (signal i j S) ν.toMeasure k (blocks φ i j R e) (signal i j S x) ξ := by
    refine cov_nonneg hN h.ne P (hT e) (hq.tame x) (fun A w₁ hw₁ hw₂ => ?_) k ξ
    have h1 := (hpos A w₁ hw₁ hw₂).2 x.val
    fin_cases e
    · exact h1.1
    · exact h1.2.1
  have cqq (k : ℕ) (x y : ↥S) (ξ : Record K) :
      0 ≤ P.cov (signal i j S) ν.toMeasure k (signal i j S x) (signal i j S y) ξ :=
    cov_nonneg hN h.ne P (hq.tame x) (hq.tame y)
      (fun A w₁ hw₁ hw₂ => ((hpos A w₁ hw₁ hw₂).2 x.val).2.2 y.val) k ξ
  have hdp : ((n:ℝ)^(-((12:ℕ):ℝ))) = d^12 := by
    rw [Real.rpow_neg hn.le,Real.rpow_natCast,inv_pow]
  rw [hdp] at hS
  have hcard : θ*d*(R:ℝ)^3 ≤ (Fintype.card ↥S : ℝ) := by
    rw [Fintype.card_coe]
    have h1 : 1 ≤ w*R := by
      have h2 : (n:ℝ) ≤ R := by exact_mod_cast r4
      calc 1 = d*n := by rw [mul_comm,hnd]
        _ ≤ w*R := mul_le_mul hwd h2 hn.le hw.le
    refine le_trans ?_ (card_slab hs hs' hw' h1)
    have h3 : θ*d ≤ w*s^2/2 := by
      have := mul_le_mul_of_nonneg_left hwd hθ.le
      calc θ*d ≤ θ*w := this
        _ = w*s^2/2 := by simp only [θ]; ring
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have hY : 0 < unit i j ν R := by
    unfold unit
    positivity
  have hrow : Real.sqrt (∑ x : ↥S, ∑ y : ↥S,
      link ν.toMeasure (signal i j S x) (signal i j S y)) ≤
        (Fintype.card ↥S : ℝ)*b*n*Real.sqrt (Cr/θ) := by
    have hsub : S ⊆ slab 1 1 R := slab_mono hs' hw'
    have hl (x y : Site) : 0 ≤ link ν.toMeasure (amp i j x) (amp i j y) := by
      have h1 := ((hpos ∅ (fun _ _ => 1) (fun _ => continuous_const) fun _ _ _ =>
        one_pos).2 x).2.2 y
      simp only [prod_empty,QuantumFieldTheory.SpinField.OrderedPhase.Radial.Positive,one_mul,integral_const,
        probReal_univ,smul_eq_mul,mul_one] at h1
      exact sub_nonneg.mpr h1
    have h1 : ∑ x : ↥S, ∑ y : ↥S, link ν.toMeasure (signal i j S x) (signal i j S y) ≤
        (Fintype.card ↥S : ℝ)*(Cr*unit i j ν R) := by
      refine (Finset.sum_le_card_nsmul _ _ (Cr*unit i j ν R) fun x _ => ?_).trans
        (by rw [nsmul_eq_mul,card_univ])
      refine le_trans ?_ (h₅ R r2 hrec x.val (hsub x.property))
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ =>
        hl x.val y)
      exact Finset.sum_coe_sort S fun y => link ν.toMeasure (amp i j x.val) (amp i j y)
    have hCr : 0 ≤ Cr*unit i j ν R ∨ Fintype.card ↥S = 0 := by
      by_cases he : Fintype.card ↥S = 0
      · exact .inr he
      · obtain ⟨x⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero he)
        exact .inl ((Finset.sum_nonneg fun y _ => hl x.val y).trans
          (h₅ R r2 hrec x.val (hsub x.property)))
    have hSpos : 0 < (Fintype.card ↥S : ℝ) := lt_of_lt_of_le (by positivity) hcard
    have hCr' : 0 ≤ Cr := by
      rcases hCr with h1 | h1
      · exact nonneg_of_mul_nonneg_left h1 hY
      · simp [h1] at hSpos
    refine (Real.sqrt_le_sqrt h1).trans ?_
    rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    have h2 : (R:ℝ)^3 ≤ (Fintype.card ↥S : ℝ)*n/θ := by
      rw [le_div_iff₀ hθ]
      have := mul_le_mul_of_nonneg_right hcard hn.le
      have e : θ*d*(R:ℝ)^3*n = (R:ℝ)^3*θ := by linear_combination θ*(R:ℝ)^3*hnd
      linarith
    have h3 : (Fintype.card ↥S : ℝ)*(Cr*unit i j ν R) ≤
        (Fintype.card ↥S : ℝ)*(Cr*((Fintype.card ↥S : ℝ)*n/θ*b^2)) := by
      unfold unit
      gcongr
    refine h3.trans ?_
    have h4 : (Fintype.card ↥S : ℝ)*(Cr*((Fintype.card ↥S : ℝ)*n/θ*b^2)) =
        ((Fintype.card ↥S : ℝ)*b)^2*(Cr/θ)*n := by
      field_simp
    have h5 : ((Fintype.card ↥S : ℝ)*b*n)^2*(Cr/θ) =
        ((Fintype.card ↥S : ℝ)*b)^2*(Cr/θ)*n*n := by ring
    rw [h4,h5]
    exact le_mul_of_one_le_right (by positivity) hn1
  have hfour (e : Fin 2) : (∫ σ, blocks φ i j R e σ ^ 4 ∂ν.toMeasure) ≤ C*v^4 := by
    have h1 := h₃ φ hφ R hR
    have h2 : C₄*v^4 ≤ C*v^4 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    fin_cases e
    · exact h1.1.trans h2
    · exact h1.2.trans h2
  have hlost := lost_le hS hq hT hv hd (hd'.trans (by norm_num)) hnd hC hfour
  have hmain := hS.link_ge hq cqq hT cTq cTT (by positivity) (by
      calc d^12 ≤ d^1 := pow_le_pow_of_le_one hd.le (hd'.trans (by norm_num)) (by norm_num)
        _ ≤ 1/2 := by rwa [pow_one]) hY hτ.le (by positivity : 0 ≤ c₀*b*v) (fun e x => by
      have h1 := hlow x.val (slab_mono le_rfl k3 x.property)
      fin_cases e
      · exact h1.1
      · exact h1.2) hlost hrow (by positivity) (by positivity : 0 < 1/(b*v*(κ/2)))
  have hnum := number_le (S := Fintype.card ↥S) (R3 := (R:ℝ)^3) (Cr := Cr) (C := Cn)
    (Nat.cast_nonneg _) hbp hv hd (hd'.trans (by norm_num)) hnd hκ hθ hτ.le hCA hcard
    (by positivity) k1 k2 k4
  rw [show blocks φ i j R 0 = front φ i j R from rfl,
    show blocks φ i j R 1 = rest φ i j R from rfl,h₁ φ hφ R hR] at hmain
  have hSn : (0:ℝ) ≤ Fintype.card ↥S := Nat.cast_nonneg _
  have hfin : c₀^2*c₁*τ*(θ*d)/32*v^2 ≤ (c₀*b*v)^2/16*(c₁*τ*Fintype.card ↥S/unit i j ν R) -
      c₀*b*v/2*(τ/unit i j ν R)*((Fintype.card ↥S : ℝ)*b*v*κ) := by
    have e : (c₀*b*v)^2/16*(c₁*τ*Fintype.card ↥S/unit i j ν R) -
        c₀*b*v/2*(τ/unit i j ν R)*((Fintype.card ↥S : ℝ)*b*v*κ) =
          c₀^2*c₁*τ/32*v^2*((Fintype.card ↥S : ℝ)/(R:ℝ)^3) := by
      simp only [κ,unit]
      change (c₀*b*v)^2/16*(c₁*τ*Fintype.card ↥S/((R:ℝ)^3*b^2)) -
        c₀*b*v/2*(τ/((R:ℝ)^3*b^2))*((Fintype.card ↥S : ℝ)*b*v*(c₀*c₁/16)) = _
      field_simp
      ring
    rw [e]
    have h1 : θ*d ≤ (Fintype.card ↥S : ℝ)/(R:ℝ)^3 := (le_div_iff₀ (by positivity)).mpr hcard
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c₀^2*c₁*τ/32*v^2)
    linarith
  have hY' : 0 ≤ c₀*b*v/2*(τ/unit i j ν R) := by positivity
  have hstep := mul_le_mul_of_nonneg_left hnum hY'
  have hNpos : (0:ℝ) < 2*((N:ℕ)-2) := by linarith
  have htot : c₀^2*c₁*τ*(θ*d)/32*v^2 ≤ 2*((N:ℝ)-2)*(v^2 -
      (∫ σ, windowField φ i R σ ^ 4 ∂ν.toMeasure)/3) := by
    refine hfin.trans (le_trans ?_ hmain)
    unfold unit at hstep ⊢
    linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ hNpos]
  change _*v^2 ≤ (v^2 - _)*_
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end

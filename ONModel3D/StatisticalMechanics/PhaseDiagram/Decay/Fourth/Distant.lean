module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cap

/-! Two pairs of windows at a distance large against the radius of the second
pair, summable/double.md section 两个小对: the gain of the distant prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth

open MeasureTheory ProbabilityTheory
open Infrared (scalarLaplace)
open QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction (Family Cap Rate Estimate estimate)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem family_mono {S : Type} [MeasurableSpace S]
    {μ : Measure (QFTInfra.LatticeMaximalCorrelation.Configuration S)} {r r' : ℕ}
    {X : QFTInfra.LatticeMaximalCorrelation.Site →
      (QFTInfra.LatticeMaximalCorrelation.Configuration S → ℝ) → Prop}
    (h : Family μ r X) (hr : r ≤ r') : Family μ r' X where
  reflection := h.reflection
  localize hF := (h.localize hF).mono (Metric.closedBall_subset_closedBall (by exact_mod_cast hr))
  bound := h.bound
  move := h.move
  mirror := h.mirror

/-- The cost of a shape without the normalization. -/
def rawCost (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (C : ℝ) (s : Shape)
    (q : ℕ) : ℝ :=
  s.amplitude^2 * s.potential^2 * (729 * 64^(q+3) * inserted i j ν (axis (2^q))) *
    (s.plain^2 * (C * 32^(q+3))) + 3 * (s.star^2 * s.plain^2 * (1024^(q+3) * deficit i j ν (q+3)))

theorem rawCost_nonneg (I : Input β i j ν) {C : ℝ} (hC : 0 ≤ C) (s : Shape) {q : ℕ}
    (hq : 1 ≤ q) : 0 ≤ rawCost i j ν C s q := by
  have hK : 0 ≤ inserted i j ν (axis (2^q)) :=
    (Energy.base I.state i j).inserted.axis_nonneg (by
      calc 2*1 = 2^1 := rfl
        _ ≤ 2^q := Nat.pow_le_pow_right two_pos hq)
  have hd := deficit_nonneg I.positive (q+3)
  unfold rawCost
  positivity

theorem mean_zero (I : Input β i j ν) (u w : Site →₀ ℝ) :
    (∫ σ, field i u σ * field j w σ ∂ν.toMeasure) = 0 :=
  Cone.two_zero I.symmetric I.ne u w

/-- The prediction of one pair by the other. -/
theorem exists_distant (I : Input β i j ν) : ∃ K C : ℝ, 0 ≤ K ∧ 0 < C ∧
    ∀ (s s' : Shape) (q q' : ℕ) (x : Site) (P w P' w' : Site →₀ ℝ), 3 ≤ q' → q' + 1 ≤ q →
      s.Normal → s'.Normal → s.radius ≤ 2^q → s'.radius ≤ 2^q'+1 →
      0 < s.potential → 0 < s'.potential → 0 ≤ s.star → 0 ≤ s'.star → 0 < s.plain → 0 < s'.plain →
      s.Fits 0 P w → s'.Fits x P' w' → ((2^(q+2) : ℕ) : ℝ) ≤ dist 0 x →
      |∫ σ, field i (s.amplitude • scalarLaplace P) σ * field j w σ *
          (field i (s'.amplitude • scalarLaplace P') σ * field j w' σ) ∂ν.toMeasure| ≤
        K * Real.sqrt (rawCost i j ν C s q * (rawCost i j ν C s' q' * (2^q' / 2^q))) ∧
      |∫ σ, field i (s.amplitude • scalarLaplace P) σ * field j w σ *
          (field i w' σ * field j (s'.amplitude • scalarLaplace P') σ) ∂ν.toMeasure| ≤
        K * Real.sqrt (rawCost i j ν C s q * (rawCost i j ν C s' q' * (2^q' / 2^q))) := by
  obtain ⟨K,hK,he⟩ := estimate (Spin N)
  obtain ⟨C,hC,hG⟩ := exists_green_bound I.state I.symmetric i
  refine ⟨K * Real.sqrt K,C,by positivity,hC,?_⟩
  intro s s' q q' x P w P' w' hq' hqq hn hn' hr hr' p1 p1' p2 p2' p3 p3' hf hf' hd
  have h8 : 8 ≤ 2^q' := (by norm_num : 8 ≤ 2^3).trans (Nat.pow_le_pow_right two_pos hq')
  have hs : 2 * 2^q' ≤ 2^q := by
    calc 2 * 2^q' = 2^(q'+1) := by rw [pow_succ]; ring
      _ ≤ 2^q := Nat.pow_le_pow_right two_pos hqq
  have e1 : 2^(q+2) = 4 * 2^q := by rw [pow_add]; ring
  have e2 : 2^(q'+2) = 4 * 2^q' := by rw [pow_add]; ring
  have f1 := twin_family I hn
  have f2 := twin_family I hn'
  have c1 := twin_cap I hG (s := s) (q := q) (by omega) (by omega) p1 p2 p3
  have c2 := twin_cap I hG (s := s') hq' hr' p1' p2' p3'
  have r1 := rawCost_nonneg I hC.le s (q := q) (by omega)
  have r2 := rawCost_nonneg I hC.le s' (q := q') (by omega)
  have k1 : capCost i j ν C s q = s.factor^2 * rawCost i j ν C s q := rfl
  have k2 : capCost i j ν C s' q' = s'.factor^2 * rawCost i j ν C s' q' := rfl
  have m1 : 0 ≤ capCost i j ν C s q := by rw [k1]; positivity
  have m2 : 0 ≤ capCost i j ν C s' q' := by rw [k2]; positivity
  have rate := he f2 (by omega) (by omega) m2 c2
  have c3 := rate (2^(q+2)) (by omega)
  have hcap : 0 ≤ K * capCost i j ν C s' q' * ((2^(q'+2) : ℕ) : ℝ) / ((2^(q+2) : ℕ) : ℝ) := by
    positivity
  have f2' := family_mono f2 (show s'.radius+1 ≤ 2^q+1 by omega)
  have f1' := family_mono f1 (show s.radius+1 ≤ 2^q+1 by omega)
  have hdp : (0:ℝ) < dist 0 x := lt_of_lt_of_le (by positivity) hd
  have key {F G : SpinConfiguration N → ℝ} (hF : Twin i j s 0 F) (hG : Twin i j s' x G) :
      |covariance F G ν.toMeasure| ≤ K * Real.sqrt K * (s.factor * s'.factor *
        Real.sqrt (rawCost i j ν C s q * (rawCost i j ν C s' q' * (2^q' / 2^q)))) := by
    have h := he.predict hK f1' f2' (by positivity) (by omega) m1 hcap c1 c3 hF hG hd
    refine h.trans ?_
    have h1 : K * ((2^(q+2) : ℕ) : ℝ) / dist 0 x ≤ K := by
      rw [div_le_iff₀ hdp]
      exact mul_le_mul_of_nonneg_left hd hK.le
    refine (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans_eq ?_
    have h2 : ((2^(q'+2) : ℕ) : ℝ) / ((2^(q+2) : ℕ) : ℝ) = 2^q' / 2^q := by
      push_cast
      rw [pow_add,pow_add,mul_div_mul_right _ _ (by norm_num)]
    rw [mul_div_assoc,h2,k1,k2,show s.factor^2 * rawCost i j ν C s q *
      (K * (s'.factor^2 * rawCost i j ν C s' q') * (2^q'/2^q)) =
        K * ((s.factor*s'.factor)^2 * (rawCost i j ν C s q *
          (rawCost i j ν C s' q' * (2^q'/2^q)))) by ring,
      Real.sqrt_mul hK.le,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (mul_nonneg hn.1.le hn'.1.le)]
    ring
  have cont (a b : Fin N) (u v : Site →₀ ℝ) : Continuous fun σ : SpinConfiguration N =>
      field a u σ * field b v σ := (continuous_field a u).mul (continuous_field b v)
  have fin {F G : SpinConfiguration N → ℝ} (cF : Continuous F) (cG : Continuous G)
      (zF : (∫ σ, F σ ∂ν.toMeasure) = 0) (h : |covariance (fun σ => s.factor * F σ)
        (fun σ => s'.factor * G σ) ν.toMeasure| ≤ K * Real.sqrt K * (s.factor * s'.factor *
        Real.sqrt (rawCost i j ν C s q * (rawCost i j ν C s' q' * (2^q' / 2^q))))) :
      |∫ σ, F σ * G σ ∂ν.toMeasure| ≤ K * Real.sqrt K *
        Real.sqrt (rawCost i j ν C s q * (rawCost i j ν C s' q' * (2^q' / 2^q))) := by
    rw [covariance_const_mul_left,covariance_const_mul_right,
      covariance_eq_sub (cF.memLp_of_hasCompactSupport (.of_compactSpace _))
        (cG.memLp_of_hasCompactSupport (.of_compactSpace _)),zF,zero_mul,sub_zero,
      ← mul_assoc,abs_mul,abs_of_pos (mul_pos hn.1 hn'.1)] at h
    have hp := mul_pos hn.1 hn'.1
    refine le_of_mul_le_mul_left (h.trans_eq (by ring)) hp
  constructor
  · exact fin (cont i j _ _) (cont i j _ _) (mean_zero I _ _)
      (key ⟨P,w,hf,.inl rfl⟩ ⟨P',w',hf',.inl rfl⟩)
  · exact fin (cont i j _ _) (cont i j _ _) (mean_zero I _ _)
      (key ⟨P,w,hf,.inl rfl⟩ ⟨P',w',hf',.inr rfl⟩)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth
end

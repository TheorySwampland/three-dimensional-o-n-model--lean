module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction.Improve

/-! The constant in the distant two-block estimate depends only on the near separated prices. Iteration removes the raw variance from both sides, including the case of a zero price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction

open MeasureTheory ProbabilityTheory QFTInfra.LatticeMaximalCorrelation
open QFTInfra.LatticeMaximalCorrelation.Normal (axis diag)
open Filter
open scoped Topology
variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
    [IsProbabilityMeasure μ] {F G H : Configuration S → ℝ} {n : QFTInfra.LatticeMaximalCorrelation.Normal}
    {a b x y z : QFTInfra.LatticeMaximalCorrelation.Site}
    {d r l J t N D : ℕ} {i j k : Fin 3} {M C K : ℝ}
    {X : QFTInfra.LatticeMaximalCorrelation.Site → (Configuration S → ℝ) → Prop}

theorem initial (h : Family μ r X) (hl : 0 < l) :
    Rate μ X l (300*(1+(r:ℝ))) := by
  intro D hD
  apply (h.cap_raw (hl.trans_le hD)).mono
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
    (by exact_mod_cast (show 1 ≤ l from hl))) (by positivity)

def Estimate (S : Type) [MeasurableSpace S] (K : ℝ) :=
  ∀ {μ : Measure (Configuration S)} [IsProbabilityMeasure μ] {r l : ℕ}
    {X : Site → (Configuration S → ℝ) → Prop} {C : ℝ},
    Family μ r X → 2*r ≤ l → 0 < l → 0 ≤ C → Cap μ X l C → Rate μ X l (K*C)

theorem estimate (S : Type) [MeasurableSpace S] :
    ∃ K : ℝ, 0 < K ∧ Estimate S K := by
  obtain ⟨A,hA,hs⟩ := small_tail (by norm_num [tolerance] : 0 < tolerance)
  have ha := charge_pos hA
  refine ⟨4*charge A,by positivity,?_⟩
  intro μ _ r l X C h hr hl hn hc
  let f (j : ℕ) := (3/4:ℝ)^j * (300*(1+r)) + 4*charge A*C
  have hi (j : ℕ) : Rate μ X l (f j) := by
    induction j with
    | zero =>
      intro D hd
      refine ((initial h hl) D hd).mono (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity))
      rw [show f 0 = 300*(1+(r:ℝ)) + 4*charge A*C by simp [f]]
      exact le_add_of_nonneg_right (by positivity)
    | succ j ih =>
      rw [show f (j+1) = (3/4)*f j + charge A*C by unfold f; rw [pow_succ]; ring]
      exact ih.improve h hr hl (by unfold f; positivity) hn hc hA hs
  have ht : Tendsto f atTop (𝓝 (4*charge A*C)) := by
    simpa only [zero_mul,zero_add] using (((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_const (300*(1+(r:ℝ)))).add_const
        (4*charge A*C))
  intro D hd i F hF
  exact ge_of_tendsto ((ht.mul_const (l:ℝ)).div_const D)
    (Eventually.of_forall fun j => hi j D hd i F hF)

theorem Estimate.predict {Y : Site → (Configuration S → ℝ) → Prop}
    (he : Estimate S K) (hk : 0 < K)
    (h : Family μ r X) (g : Family μ r Y)
    (hl : 0 < l) (hr : 2*r ≤ l)
    (hm : 0 ≤ M) (hc : 0 ≤ C) (hf : Cap μ X l M) (hg : Cap μ Y l C)
    (hF : X x F) (hG : Y y G) (hd : (l:ℝ) ≤ dist x y) :
    |covariance F G μ| ≤ K * (l:ℝ) / dist x y * Real.sqrt (M*C) := by
  obtain ⟨i,hi⟩ := exists_dist_eq_coord x y
  let D := (x i-y i).natAbs
  have hD : dist x y = (D:ℝ) := by
    rw [hi,← Int.cast_sub,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
  rw [hD] at hd ⊢
  have hle : l ≤ D := by exact_mod_cast hd
  have ha := he h hr hl hm hf D hle
  have hb := he g hr hl hc hg D hle
  refine (ha.cross hb h g (hr.trans hle) hF hG hD.ge).trans_eq ?_
  rw [show K*M*l/D * (K*C*l/D) = (K*l/D)^2 * (M*C) by ring,
    Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction
end

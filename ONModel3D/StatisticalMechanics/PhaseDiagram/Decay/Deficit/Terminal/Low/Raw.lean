module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Low.Average
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Box
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Posterior

/-! At the last order the number of raw sites is polynomial in the order. A direct
bound of the inverse moment series suffices for the fixed low orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset Table.Partition MeasureTheory Mirror

variable {J Ω : Type} [DecidableEq J] [Fintype J]

theorem abs_inverse (m : Series J ℝ) (hm : ∀ B, |m B| ≤ 1) (A : Finset J) :
    |inver m A| ≤ ((Fintype.card J:ℝ)^2)^#A := by
  have h (π : Finpartition A) : |(-1:ℝ)^#π.parts * (π.parts.card.factorial:ℝ) *
      ∏ B ∈ π.parts, m B| ≤ (#A:ℝ)^#A := by
    rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast,abs_prod π.parts m]
    refine (mul_le_of_le_one_right (by positivity)
      (prod_le_one₀ (fun _ _ => abs_nonneg _) (fun B _ => hm B))).trans ?_
    exact_mod_cast (Nat.factorial_le π.card_parts_le_card).trans (Nat.factorial_le_pow #A)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun π _ => h π).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_univ]
  refine (mul_le_mul_of_nonneg_right (card_partition_le A) (by positivity)).trans ?_
  rw [← mul_pow,← sq]
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (card_le_univ _)) 2) _

omit [Fintype J] in
theorem removal_inverse (m : Series J ℝ) : expo (-loga m) = inver m := by
  have h := inver_mul m
  rw [← expo_loga] at h
  exact left_inv_eq_right_inv (expo_neg_mul _) (by rw [mul_comm]; exact h)

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem abs_appell {Q : J → Ω → ℝ} (hq : ∀ j ω, |Q j ω| ≤ 1)
    (hm : ∀ A : Finset J, Integrable (fun ω => ∏ j ∈ A, Q j ω) μ)
    (ω : Ω) : |Tensor.appell (state μ) Q id ω| ≤ (2 * (Fintype.card J:ℝ)^2)^(Fintype.card J) := by
  have hprod (A : Finset J) (x : Ω) : |∏ j ∈ A, Q j x| ≤ 1 := by
    rw [abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => hq _ _
  have hmean (A : Finset J) : |moment (state μ) Q A| ≤ 1 := by
    refine (abs_integral_le_integral_abs).trans ?_
    simpa using integral_mono (hm A).abs (integrable_const (1:ℝ)) (hprod A)
  have hc (A : Finset J) : |inver (moment (state μ) Q) A| ≤
      ((Fintype.card J:ℝ)^2)^(Fintype.card J) := by
    refine (abs_inverse _ hmean A).trans ?_
    rcases Nat.eq_zero_or_pos (Fintype.card J) with hz | hh
    · rw [show #A = 0 by have := card_le_univ A; omega,hz,pow_zero]
    exact pow_le_pow_right₀ (one_le_pow₀ (by exact_mod_cast hh : (1:ℝ) ≤ Fintype.card J))
      (card_le_univ _)
  rw [Tensor.appell,corrected_eq]
  change |(power (fun j => Q j ω) * expo (-loga (moment (state μ) Q))) univ| ≤ _
  rw [removal_inverse,Series.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => ((Fintype.card J:ℝ)^2)^(Fintype.card J))
    fun A _ => ?_).trans ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hprod A ω)).trans (hc _)
  · rw [sum_const,card_powerset,card_univ,nsmul_eq_mul,mul_pow]
    push_cast
    rfl

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R k q : ℕ} {p : ℤ}

theorem signal_one (h : Setting β ν i j) (hY : 1 ≤ unit i j ν R) (x : Site)
    (σ : SpinConfiguration N) : |signalAt i j ν R x σ| ≤ 1 := by
  have ha : |amp i j x σ| ≤ 1 := (Screen.signal_bounded h {x}).bounded ⟨x,by simp⟩ σ
  rw [signalAt,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),div_le_one (by positivity)]
  exact ha.trans (Real.one_le_sqrt.mpr hY)

theorem appell_one (h : Setting β ν i j) (hY : 1 ≤ unit i j ν R)
    (x : Fin k → Site) (σ : SpinConfiguration N) :
    |appellAt i j ν R x σ| ≤ (2 * (k:ℝ)^2)^k := by
  have hh := abs_appell (μ := ν.toMeasure) (Q := fun a => signalAt i j ν R (x a))
    (fun a => signal_one h hY _) (fun A => (continuous_finsetProd A
      fun a _ => signal_continuous i j ν R (x a)).integrable_of_hasCompactSupport
        (.of_compactSpace _)) σ
  rw [Fintype.card_fin] at hh
  exact hh

theorem forecast_one (h : Setting β ν i j) (hY : 1 ≤ unit i j ν R) (hq : 1 ≤ q)
    (x : Fin k → Site) : forecast i j ν R q p x ≤ (2 * (k:ℝ)^2)^k := by
  have hm : MemLp (appellAt i j ν R x) q ν.toMeasure :=
    (appell_continuous x).memLp_of_hasCompactSupport (.of_compactSpace _)
  have h₁ : Integrable (fun σ => |appellAt i j ν R x σ|^q) ν.toMeasure := by
    simpa only [Real.norm_eq_abs] using hm.integrable_norm_pow (by omega)
  have h₂ := (cond_moment (Screen.past_le p) hq hm).trans
    (integral_mono h₁ (integrable_const ((((2:ℝ) * k^2)^k)^q)) fun σ =>
      pow_le_pow_left₀ (abs_nonneg _) (appell_one h hY x σ) _)
  refine (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h₂
    (by positivity : 0 ≤ 1/(q:ℝ))).trans_eq ?_
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul]
  have hq' : 0 < q := hq
  rw [← Real.rpow_natCast_mul (by positivity),one_div,mul_inv_cancel₀ (by positivity),Real.rpow_one]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end

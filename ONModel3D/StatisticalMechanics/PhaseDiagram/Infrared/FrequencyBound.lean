module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Frequency

/-! In dimension three, the low momenta are estimated by the sum of
inverse dispersions and the mass of the source. The complement uses the
pointwise dispersion bound and Parseval. Both dispersion bounds use the
centred momentum cube of the fixed finite-lattice library. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open StatMech.FrontierA

variable {k : ℕ}

theorem frequencyCost_le_split (f : DyadicTorus k → ℝ) (M : ℕ) :
    frequencyCost f ≤
      (1 / (isingDyadicSide k : ℝ)^3 * ∑ p ∈ isingTorusLowMomentum 3 k M,
        (isingTorusCharacterDispersion (isingTorusMomentumChar p))⁻¹) * (∑ x, |f x|)^2 +
      (isingDyadicSide k : ℝ)^2 / (16 * ((M + 1 : ℕ) : ℝ)^2) * ∑ x, f x ^ 2 := by
  let S := isingTorusLowMomentum 3 k M
  let D (p : DyadicTorus k) := (isingTorusCharacterDispersion (isingTorusMomentumChar p))⁻¹
  let w (p : DyadicTorus k) := Complex.normSq (finiteTorusFourierCoeff f (isingTorusMomentumChar p))
  let H := (isingDyadicSide k : ℝ)^2 / (16 * ((M + 1 : ℕ) : ℝ)^2)
  have hH : 0 ≤ H := by unfold H; positivity
  have bound (p : DyadicTorus k) :
      D p * w p ≤ (if p ∈ S then D p else 0) * (∑ x, |f x|)^2 + H * w p := by
    have hw : 0 ≤ w p := Complex.normSq_nonneg _
    by_cases hp : p ∈ S
    · rw [ite_eq_left hp]
      have hp0 := (isingTorusLowMomentum_mem_iff p).mp hp
      have hd : 0 ≤ D p := inv_nonneg.mpr (isingTorusCharacterDispersion_pos_of_ne_zero _
        ((isingTorusMomentumChar_eq_zero_iff p).not.mpr hp0.1)).le
      exact (mul_le_mul_of_nonneg_left (normSq_fourierCoeff_le f _) hd).trans
        (le_add_of_nonneg_right (mul_nonneg hH hw))
    · rw [ite_eq_right hp,zero_mul,zero_add]
      apply mul_le_mul_of_nonneg_right _ hw
      by_cases hp0 : p = 0
      · subst p
        simpa [D,isingTorusCharacterDispersion] using hH
      · exact isingTorusCharacterDispersion_inverse_le_of_not_lowMomentum p hp0 hp
  have hsum : (∑ p, w p) = (Fintype.card (DyadicTorus k) : ℝ) * ∑ x, f x ^ 2 :=
    (Equiv.sum_comp isingTorusMomentumEquiv
      (fun χ => Complex.normSq (finiteTorusFourierCoeff f χ))).trans (Periodic.parseval f)
  have hcard : (Fintype.card (DyadicTorus k) : ℝ) = (isingDyadicSide k : ℝ)^3 := by
    exact_mod_cast isingDyadicTorus_card 3 k
  have hside : 0 < (isingDyadicSide k : ℝ) := by exact_mod_cast isingDyadicSide_pos k
  rw [frequencyCost_eq_momentum]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
    (fun p _ => bound p)) (by positivity)).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,← Finset.mul_sum,hsum,hcard]
  change _ = (1 / (isingDyadicSide k : ℝ)^3 * ∑ p ∈ S, D p) * (∑ x, |f x|)^2 + H * ∑ x, f x ^ 2
  field_simp

theorem exists_frequencyCost_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ A k : ℕ, 0 < A → 2 * A ≤ isingDyadicSide k →
      ∀ f : DyadicTorus k → ℝ, frequencyCost f ≤
        C / (A : ℝ) * (∑ x, |f x|)^2 + C * (A : ℝ)^2 * ∑ x, f x ^ 2 := by
  obtain ⟨C,hC,hLow⟩ := isingTorusLowMomentum_inverseDispersion_le (d := 3) (by decide)
  refine ⟨C + 1,by positivity,fun A k hA hk f => ?_⟩
  let M := isingDyadicSide k / (2 * A)
  have h2 : 0 < 2 * A := by omega
  have hM : 1 ≤ M := (Nat.le_div_iff_mul_le h2).mpr (by simpa using hk)
  have hcut : M * (2 * A) ≤ isingDyadicSide k := Nat.div_mul_le_self _ _
  have hhalf : M ≤ isingDyadicSide k / 2 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      ((Nat.mul_le_mul_left M (by omega : 2 ≤ 2 * A)).trans hcut)
  have hside : 0 < (isingDyadicSide k : ℝ) := by exact_mod_cast isingDyadicSide_pos k
  have hratio : (M : ℝ) / isingDyadicSide k ≤ 1 / (A : ℝ) := by
    rw [div_le_div_iff₀ hside (by positivity),one_mul]
    exact_mod_cast (Nat.mul_le_mul_left M (by omega : A ≤ 2 * A)).trans hcut
  have hlow := hLow k M hM hhalf
  rw [show 3 - 2 = (1 : ℕ) from rfl,pow_one] at hlow
  have hhigh : (isingDyadicSide k : ℝ)^2 / (16 * ((M + 1 : ℕ) : ℝ)^2) ≤ (A : ℝ)^2 := by
    have hlt : isingDyadicSide k < (M + 1) * (2 * A) :=
      (Nat.div_lt_iff_lt_mul h2).mp (Nat.lt_succ_self M)
    have hle : (isingDyadicSide k : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * (2 * (A : ℝ)) := by
      exact_mod_cast hlt.le
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ (((M + 1 : ℕ) : ℝ) * (2 * (A : ℝ)))^2 := pow_le_pow_left₀ hside.le hle _
      _ = (A : ℝ)^2 * (4 * ((M + 1 : ℕ) : ℝ)^2) := by ring
      _ ≤ _ := by gcongr; norm_num
  refine (frequencyCost_le_split f M).trans (add_le_add
    (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  · refine (hlow.trans (mul_le_mul_of_nonneg_left hratio hC.le)).trans ?_
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · exact hhigh.trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end

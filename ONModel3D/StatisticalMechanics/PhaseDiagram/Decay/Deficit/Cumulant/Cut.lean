module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Bound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Average

/-! The error of one cut of every factor with exponential moments in the mean of a product, the
first part of lemma 4 of research/phase-diagram/work/deficit-merge.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant

open MeasureTheory Finset Function

variable {Ω ι : Type} [DecidableEq ι]

theorem clip_measurable {m : MeasurableSpace Ω} {F : Ω → ℝ} (h : Measurable F) (T : ℝ) :
    Measurable (clip T F) := measurable_const.max (h.min measurable_const)

/-- The change of a product when every factor is replaced by a smaller one. -/
theorem abs_prod_sub_le {κ : Type*} [DecidableEq κ] (s : Finset κ) {x y : κ → ℝ}
    (h : ∀ k ∈ s, |y k| ≤ |x k|) : |∏ k ∈ s, x k - ∏ k ∈ s, y k| ≤
      ∑ k ∈ s, |x k - y k| * ∏ l ∈ s.erase k, |x l| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih := ih fun k hk => h k (mem_insert_of_mem hk)
    have h1 : ∏ k ∈ s, |y k| ≤ ∏ k ∈ s, |x k| :=
      prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k hk => h k (mem_insert_of_mem hk)
    rw [prod_insert ha, prod_insert ha, sum_insert ha, erase_insert ha,
      show x a * ∏ k ∈ s, x k - y a * ∏ k ∈ s, y k =
        (x a - y a) * ∏ k ∈ s, y k + x a * (∏ k ∈ s, x k - ∏ k ∈ s, y k) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_prod]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    · rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left ih (abs_nonneg _)).trans_eq ?_
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hka : a ≠ k := fun e => ha (e ▸ hk)
      rw [erase_insert_of_ne hka, prod_insert fun e => ha (mem_of_mem_erase e)]
      ring

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The part of a function with second moment one above the cut. -/
theorem mean_excess_le {Z : Ω → ℝ} (hZ : Tame Z) (h : ∫ ω, Z ω ^ 2 ∂μ ≤ 1) {T : ℝ} (hT : 0 < T) :
    ∫ ω, |Z ω - clip T Z ω| ∂μ ≤ T⁻¹ := by
  have point (ω : Ω) : |Z ω - clip T Z ω| ≤ T⁻¹ * Z ω ^ 2 := by
    by_cases hω : |Z ω| ≤ T
    · have := abs_le.1 hω
      rw [clip, min_eq_left this.2, max_eq_right this.1, sub_self, abs_zero]; positivity
    · have h1 : |Z ω - clip T Z ω| ≤ |Z ω| := by
        rw [clip]
        rcases le_total 0 (Z ω) with h0 | h0
        · rw [abs_of_nonneg h0] at hω ⊢
          rw [min_eq_right (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]
          linarith
        · rw [abs_of_nonpos h0] at hω ⊢
          rw [min_eq_left (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
          linarith
      refine h1.trans ?_
      rw [← sq_abs, inv_mul_eq_div, le_div_iff₀ hT, sq]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  refine (integral_mono (hZ.sub (hZ.clip T)).abs.integrable
    ((Tame.const _).mul (hZ.pow 2)).integrable point).trans ?_
  rw [integral_const_mul]
  exact mul_le_of_le_one_right (by positivity) h

/-- The first cuts of lemma 4: all factors with exponential moments are cut. -/
theorem separate_cut_test {i : ι} {C : Finset (Option ι)} (hi : some i ∉ C) {Y Y' : Ω → ℝ}
    (hY : Tame Y) (hY' : Tame Y') {G : Option ι → Ω → ℝ} (hG : ∀ k, Tame (G k))
    {a b e τ : ℝ} (ha : 0 < a) (hb : 0 < b) (he : 0 < e)
    (hτ : 0 ≤ τ) {H : ι → ℝ} (hH : ∀ k, some k ∈ C → 0 < H k)
    (mG : ∀ k, some k ∈ C → Mom μ (H k) (G (some k))) {D k : ℕ} (hZ : Pairs μ ι D (G none))
    (hD : 2 * (#C + 1) ≤ D)
    (hk : (1 + k) * D * 3 ≤ τ) (hex : e = Real.exp (-k/2))
    (sY : Size μ D a Y') (sd : Size μ D b fun ω => Y ω - Y' ω) :
    |(∫ ω, Y ω * ∏ k ∈ C, G k ω ∂μ) - ∫ ω, Y' ω * ∏ k ∈ C,
        (k.elim (G none) fun l => clip (τ * H l) (G (some l))) ω ∂μ| ≤
      (b + #C * (2 * e * a)) * (D ^ #C * mass H C) := by
  set G' : Option ι → Ω → ℝ := fun k => k.elim (G none) fun l => clip (τ * H l) (G (some l))
  have hD2 : 2 ≤ D := by omega
  have hD0 : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hD1 : (1:ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have hG' (k) : Tame (G' k) := by
    cases k with
    | none => exact hG none
    | some l => exact (hG _).clip _
  let K : ι → ℝ := fun l => D * H l
  have fit : Tested μ D G K C := ⟨hG, hZ, fun l hl =>
    ⟨mul_pos hD0 (hH l hl), (mG l hl).size (hG _) (hH l hl).le hD2⟩⟩
  have massK : mass K C ≤ D ^ #C * mass H C := mass_scale_le hD1 hH
  have mpos : 0 < mass H C := mass_pos hH
  have tP : Tame fun ω => ∏ k ∈ C, G k ω := Tame.prod C fun k _ => hG k
  have tP' : Tame fun ω => ∏ k ∈ C, G' k ω := Tame.prod C fun k _ => hG' k
  have small (ω : Ω) (k) (hk : k ∈ C) : |G' k ω| ≤ |G k ω| := by
    cases k with
    | none => exact le_rfl
    | some l => exact abs_clip_le (mul_nonneg hτ (hH l hk).le) _ ω
  have first : ∫ ω, |Y ω - Y' ω| * ∏ k ∈ C, |G k ω| ∂μ ≤ b * (D ^ #C * mass H C) :=
    (fit.mean_insert hi hD (hY.sub hY') hb sd).trans
      (mul_le_mul_of_nonneg_left massK hb.le)
  have other (k) (hk' : k ∈ C) : ∫ ω, |Y' ω| * (|G k ω - G' k ω| * ∏ l ∈ C.erase k, |G l ω|) ∂μ ≤
      2 * e * a * (D ^ #C * mass H C) := by
    cases k with
    | none => simp [G', -mul_eq_mul_left_iff]; positivity
    | some l =>
      have hl := hH l hk'
      have fit' : Tested μ D (update G (some l) fun ω => G (some l) ω - G' (some l) ω)
          (update K l (2 * D * H l * e)) C := by
        refine ⟨fun k => ?_, ?_, fun n hn => ?_⟩
        · by_cases h : k = some l
          · rw [h, update_self]; exact (hG _).sub (hG' _)
          · rw [update_of_ne h]; exact hG k
        · rw [update_of_ne (Option.some_ne_none l).symm]; exact hZ
        · by_cases h : n = l
          · rw [h, update_self, update_self]
            exact ⟨by positivity, hex ▸ (mG l hk').excess (hG _) hl hD2 hk⟩
          · rw [update_of_ne h, update_of_ne fun e => h (Option.some.inj e)]
            exact fit.2.2 n hn
      have hn := notMem_erase (some l) C
      have m1 : mass (update K l (2 * D * H l * e)) C = 2 * e * mass K C := by
        rw [← insert_erase hk', mass_insert hn, mass_insert hn, mass_update hn, update_self]
        ring
      have := fit'.mean_insert hi hD hY' ha sY
      rw [m1] at this
      refine le_trans (le_of_eq (congrArg _ (funext fun ω => ?_)))
        (this.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          massK (by positivity)) ha.le) (by ring)))
      rw [← mul_prod_erase C _ hk', update_self]
      exact congrArg _ (congrArg _ (prod_congr rfl fun n hn' => by
        rw [update_of_ne (ne_of_mem_erase hn')]))
  have point (ω : Ω) : |Y ω * ∏ k ∈ C, G k ω - Y' ω * ∏ k ∈ C, G' k ω| ≤
      |Y ω - Y' ω| * ∏ k ∈ C, |G k ω| +
        ∑ k ∈ C, |Y' ω| * (|G k ω - G' k ω| * ∏ l ∈ C.erase k, |G l ω|) := by
    rw [show Y ω * ∏ k ∈ C, G k ω - Y' ω * ∏ k ∈ C, G' k ω = (Y ω - Y' ω) * ∏ k ∈ C, G k ω +
      Y' ω * (∏ k ∈ C, G k ω - ∏ k ∈ C, G' k ω) by ring, ← mul_sum]
    refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_prod]) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_prod_sub_le C (small ω)) (abs_nonneg _)
  have t1 : Tame fun ω => |Y ω - Y' ω| * ∏ k ∈ C, |G k ω| :=
    (hY.sub hY').abs.mul (Tame.prod C fun k _ => (hG k).abs)
  have t2 (k) : Tame fun ω => |Y' ω| * (|G k ω - G' k ω| * ∏ l ∈ C.erase k, |G l ω|) :=
    hY'.abs.mul (((hG k).sub (hG' k)).abs.mul (Tame.prod _ fun l _ => (hG l).abs))
  rw [← integral_sub (hY.mul tP).integrable (hY'.mul tP').integrable]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    ((hY.mul tP).sub (hY'.mul tP')).abs.integrable
      (t1.add (Tame.sum C fun k _ => t2 k)).integrable point).trans ?_)
  rw [integral_add t1.integrable (Tame.sum C fun k _ => t2 k).integrable,
    integral_finsetSum C fun k _ => (t2 k).integrable, add_mul]
  refine add_le_add first ((sum_le_card_nsmul C _ _ other).trans_eq ?_)
  rw [nsmul_eq_mul]; ring

theorem separate_cut {i : ι} {C : Finset (Option ι)} (hi : some i ∉ C) {Y Y' : Ω → ℝ}
    (hY : Tame Y) (hY' : Tame Y') {G : Option ι → Ω → ℝ} (hG : ∀ k, Tame (G k))
    (hZ : ∫ ω, G none ω ^ 2 ∂μ ≤ 1) {a b e τ : ℝ} (ha : 0 < a) (hb : 0 < b) (he : 0 < e)
    (hτ : 0 ≤ τ) {H : ι → ℝ} (hH : ∀ k, some k ∈ C → 0 < H k)
    (mG : ∀ k, some k ∈ C → Mom μ (H k) (G (some k))) {D k : ℕ} (hD : 2 * (#C + 1) ≤ D)
    (hk : (1 + k) * D * 3 ≤ τ) (hex : e = Real.exp (-k/2))
    (sY : Size μ D a Y') (sd : Size μ D b fun ω => Y ω - Y' ω) :
    |(∫ ω, Y ω * ∏ k ∈ C, G k ω ∂μ) - ∫ ω, Y' ω * ∏ k ∈ C,
        (k.elim (G none) fun l => clip (τ * H l) (G (some l))) ω ∂μ| ≤
      (b + #C * (2 * e * a)) * (D ^ #C * mass H C) :=
  separate_cut_test hi hY hY' hG ha hb he hτ hH mG (pairs_of_square (hG none) hZ)
    hD hk hex sY sd

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant
end

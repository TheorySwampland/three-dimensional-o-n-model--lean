module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Margin
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Point

/-! Record scale and the local assumptions for retained differences. The full position
price is common to all choices of signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset MeasureTheory Cumulant Cumulant.Model

variable {ι : Type} [Fintype ι] [DecidableEq ι] {x z : ι → Site} {d : ι → ℕ}
  {n J r : ℕ} {L ρ M : ℝ} {T : Finset ι}

/-- All retained labels have a small cell and all separated projections. -/
structure Retain (M L : ℝ) (x z : ι → Site) (d : ι → ℕ) (T : Finset ι) : Prop where
  side : ∀ k ∈ T, 1 ≤ d k ∧ M^40 ≤ L / d k
  step : ∀ k ∈ T, ∀ u, Even (z k u) ∧ |z k u| ≤ (d k:ℤ)
  sep : ∀ k ∈ T, Clear x z (margin M L (d k)) k

theorem last_power (hn : 1 ≤ (n:ℝ)) (hρ : ρ ≤ 2)
    (hJL : ((n:ℝ)^20)^J ≤ L) (hLJ : L ≤ ((n:ℝ)^20)^13 * ((n:ℝ)^20)^J) :
    (L / ((n:ℝ)^20)^J)^(ρ*r) ≤ (n:ℝ)^(520*r) := by
  have hn₀ := zero_lt_one.trans_le hn
  have h₁ : 1 ≤ L / ((n:ℝ)^20)^J := (one_le_div (by positivity)).2 hJL
  have h₂ : L / ((n:ℝ)^20)^J ≤ ((n:ℝ)^20)^13 := (div_le_iff₀ (by positivity)).2 hLJ
  calc _ ≤ (L / ((n:ℝ)^20)^J)^((2:ℝ)*r) := Real.rpow_le_rpow_of_exponent_le h₁
          (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg _))
    _ = (L / ((n:ℝ)^20)^J)^(2*r) := by rw [← Real.rpow_natCast _ (2*r)]; push_cast; rfl
    _ ≤ (((n:ℝ)^20)^13)^(2*r) := pow_le_pow_left₀ (by linarith) h₂ _
    _ = _ := by rw [← pow_mul, ← pow_mul]; congr 1; ring

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- Estimate of a signed sample on a wide family. -/
theorem sample_point (h : Setting β ν i j) (hρ₀ : 1 ≤ ρ) (hρ : ρ ≤ 1.0001) (C₀ : ℝ) :
    ∃ n₀ : ℕ, 15 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ R : ℕ, 1 ≤ R → IsRecord (double i j ν) ρ C₀ R →
      ∀ L : ℝ, 1 ≤ L → L ≤ R → ∀ (ι : Type) [Fintype ι] [DecidableEq ι], 1 ≤ Fintype.card ι →
        26 * Fintype.card ι ≤ n → ∀ (D : Finset (Finset (Option ι))), Family D →
          (∀ k, ∃ B ∈ D, some k ∈ B) → (∑ B ∈ D, #B) ≤ 26 * Fintype.card ι →
          ∀ (x z : ι → Site) (d : ι → ℕ) (T : Finset ι), Wide ((n:ℝ)^20) L D x →
            Retain ((n:ℝ)^20) L x z d T →
              |alt T (fun U => sample i j ν (fun _ => 0) D (shifted x z U))| ≤
                (n:ℝ)^(3054 * Fintype.card ι) * (double i j ν R * (R/L)^ρ)^Fintype.card ι *
                (∏ k ∈ T, (L/d k)^(-(1/4):ℝ)) * Count.fullPrice L x := by
  have hρ' : 0 ≤ ρ := by linarith
  obtain ⟨c,C,a,n₀,_,hi⟩ := record_input h (ε := 1/10^6) (by norm_num) (by norm_num) hρ'
    (by linarith) C₀ 8
  refine ⟨max n₀ 15, le_max_right _ _, fun n hn R hR hrec L hL hLR ι _ _ hr hm D hD hc hl
    x z d T hw ht => ?_⟩
  obtain ⟨hg,hi'⟩ := hi n ((le_max_left _ _).trans hn)
  have hn₁ : 1 ≤ (n:ℝ) := by linarith [hg.base]
  have hn₀ := zero_lt_one.trans_le hn₁
  have hnM : (n:ℝ) ≤ (n:ℝ)^20 := le_self_pow₀ hn₁ (by norm_num)
  have hM : 15 ≤ (n:ℝ)^20 := by linarith [hg.base]
  have hM' : 1 < (n:ℝ)^20 := by linarith
  have hd : (Fintype.card ι:ℝ) ≤ (n:ℝ)^20 := (Nat.cast_le.mpr (by omega)).trans hnM
  obtain ⟨J,hJ,hJL,hLJ,_⟩ := Count.exists_last (ε := 1/10^6) hM' (by norm_num) le_rfl hL
  obtain ⟨hP,hS,I,h₀,hJL'⟩ := hi' R hR hrec L J (26*Fintype.card ι) hLR hJL (by omega) hm
  obtain ⟨τ,hτ,hp⟩ := exists_plan (M := n^20) (x := x) (z := z) (b := d) (T := T)
    (by push_cast; exact hM') hL (by push_cast; exact hLJ) (by norm_num : (1/10^6:ℝ) ≤ 1/2)
    (by push_cast; exact ht.side) ht.step (by push_cast; exact ht.sep)
  have hMcast : ((n^20:ℕ):ℝ) = (n:ℝ)^20 := by push_cast; rfl
  have he := record_bound (Z₀ := weight ((n:ℝ)^20) L x) h hg hP hS I h₀ hρ₀ hJL' hm le_rfl
    hD hc hl hp fun t s hs => by
      rw [← hMcast]
      exact cost_weight (by change 15 ≤ ((n^20:ℕ):ℝ); rwa [hMcast])
        (by change _ ≤ ((n^20:ℕ):ℝ); rwa [hMcast]) hρ' hρ (by norm_num [choice]) le_rfl hL
        (by simpa only [choice, hMcast] using hJ) hJL' hD hc (by simpa only [choice, hMcast] using hw) hs
  rw [hτ, prod_saving, weight] at he
  have hb := (Growth.profile h.state h.ne).double_pos R
  have hg' : 0 ≤ ∏ k ∈ T, (L/d k)^(-(1/4):ℝ) := prod_nonneg fun _ _ => by positivity
  have hf : 0 ≤ Count.fullPrice L x := (Real.exp_pos _).le
  refine he.trans ?_
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (last_power (r := Fintype.card ι) hn₁ (by linarith : ρ ≤ 2)
      hJL hLJ) (by positivity)) (by positivity)) hg')
  rw [← pow_mul, show 3054 * Fintype.card ι = 59*(26*Fintype.card ι) +
    520*Fintype.card ι + 20*(50*Fintype.card ι) by ring, pow_add, pow_add]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end

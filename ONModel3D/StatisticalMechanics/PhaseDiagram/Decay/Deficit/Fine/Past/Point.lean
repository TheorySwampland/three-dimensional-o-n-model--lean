module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past.Layer

/-! A bound uniform in the past insertion at every admissible tuple of positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past

open Finset MeasureTheory Cumulant Cumulant.Model
open Mirror.Merge (Levels)

variable {ι : Type} [DecidableEq ι] [Fintype ι] {x z : ι → Site} {τ d : ι → ℕ}
  {g : ι → ℝ} {P : Param} {p : ℤ}
  {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {β C : ℝ}
  {ε c L b ρ Z₀ : ℝ} {a n J m q : ℕ} {Z : SpinConfiguration N → ℝ}

def power (q : ℕ) := 48*(26+q) + 11*((26+q)*q) + 2440 + 20*50

theorem point (h : Setting β ν i j) (hρ₀ : 1 ≤ ρ) (hρ : ρ ≤ 1.0001) (C₀ : ℝ)
    (q : ℕ) (hq : 2 ≤ q) :
    ∃ n₀ : ℕ, 15 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ R : ℕ, 1 ≤ R → IsRecord (double i j ν) ρ C₀ R →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι], 1 ≤ Fintype.card ι →
        (26+q) * Fintype.card ι * q ≤ n → ∀ p : ℤ, ∀ Z, Dual ν.toMeasure q Z →
          Measurable[past N p] Z → ∀ (x z : ι → Site) (d : ι → ℕ) (T : Finset ι),
            (∀ U, Zone ((n:ℝ)^20) R p (shifted x z U)) →
            Retain (((n^5:ℕ):ℝ)^20) R x z d T →
              |mixed T (sample i j ν Z {block ι}) x z| ≤
                (n:ℝ)^(power q * Fintype.card ι) * (double i j ν R)^Fintype.card ι *
                  rate T R d (1/4) * Count.fullPrice R x := by
  have hρ' : 0 ≤ ρ := by linarith
  obtain ⟨c,C,a,n₀,hc,hi⟩ := record_input h (ε := 1/10^6) (by norm_num) (by norm_num) hρ'
    (by linarith) C₀ 1125
  obtain ⟨n₁,h₁⟩ := exists_nat_ge (c*(q:ℝ)^6*(a:ℝ)^6)
  refine ⟨max 15 (max n₀ n₁),le_max_left _ _,fun n hn R hR hrec ι _ _ hr hm p Z hz he x z d T hx ht => ?_⟩
  obtain ⟨hg,hi'⟩ := hi n (by omega)
  have hn' : 15 ≤ (n:ℝ) := by linarith [hg.base]
  have hn₀ : 1 ≤ (n:ℝ) := by linarith
  have hL : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have hr₀ : 1 ≤ (26+q)*Fintype.card ι := by
    have := Nat.mul_le_mul_left (26+q) hr
    omega
  have hdm : Fintype.card ι ≤ n := (Nat.le_mul_of_pos_left _ (by omega : 0 < 26+q)).trans
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < q)).trans hm)
  have hM : 1 < ((n:ℝ)^20) := one_lt_pow₀ (by linarith) (by decide)
  obtain ⟨J,hJ⟩ := Mirror.Merge.exists_levels hM hL
  obtain ⟨hP,_,I,h₀,_⟩ := hi' R hR hrec R J _ le_rfl hJ.low (by exact Nat.mul_pos hr₀ (by omega)) hm
  obtain ⟨τ,hτ,hplan⟩ := plan hJ hL ht
  have ha := record (Z₀ := weight ((n:ℝ)^20) R x) h hg hP I h₀ hρ₀ (by linarith)
    (by norm_num) hc hJ (h₁.trans (Nat.cast_le.mpr (by omega))) hm le_rfl hr hplan hx hz he
    fun _ _ hs => cost_full hJ hL hn' hρ' hρ hr hdm hs
  have hR' : 0 < (R:ℝ) := by linarith
  rw [hτ,prod_saving,weight,div_self hR'.ne',Real.one_rpow,mul_one] at ha
  have hb := (Growth.profile h.state h.ne).double_pos R
  have ht' : 0 ≤ ∏ k ∈ T, ((R:ℝ)/d k)^(-(1/4):ℝ) := prod_nonneg fun _ _ => by positivity
  have hf : 0 ≤ Count.fullPrice R x := (Real.exp_pos _).le
  refine ha.trans ?_
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Mirror.Merge.last_power (d := Fintype.card ι) hn₀ hρ' hρ hJ)
      (by positivity)) (by positivity)) ht')
  rw [← pow_mul, show power q * Fintype.card ι = (48*((26+q)*Fintype.card ι) +
    11*((26+q)*Fintype.card ι*q)) + 2440*Fintype.card ι + 20*(50*Fintype.card ι)
      by unfold power; ring, pow_add, pow_add]
  unfold rate
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past
end

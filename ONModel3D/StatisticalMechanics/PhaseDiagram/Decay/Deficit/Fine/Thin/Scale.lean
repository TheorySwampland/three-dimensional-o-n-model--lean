module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin.Single

/-! One-site prediction at a depth comparable to the layer width, with no loss in the record radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin

open Finset MeasureTheory Cumulant
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {p a : ℤ} {x z o : Site} {q t k l d n w R s : ℕ} {β ρ b B m : ℝ}
  {Z F : SpinConfiguration N → ℝ} {H : Site → Site → ℝ} {γ : Site → ℝ}

/-- Uniform size of a normalized reading at depth comparable to w. -/
def scale (R w : ℕ) : ℝ := ((R:ℝ)/w)^2 / √((R:ℝ)^3)

theorem scale_pos (hw : 1 ≤ w) (hR : 1 ≤ R) : 0 < scale R w := by
  unfold scale
  positivity

theorem divide (hw : 1 ≤ w) (hl : w ≤ R) (hρ : ρ ≤ 1.0001) (hb : 0 < b) (hB : 0 ≤ B) :
    B * (b * ((R:ℝ)/w)^ρ) / √((R:ℝ)^3*b^2) ≤ B * scale R w := by
  have hw' : 1 ≤ (R:ℝ)/w := (one_le_div (by positivity)).mpr (Nat.cast_le.mpr hl)
  have h : ((R:ℝ)/w)^ρ ≤ ((R:ℝ)/w)^2 := by
    rw [← Real.rpow_natCast _ 2]
    exact Real.rpow_le_rpow_of_exponent_le hw' (by push_cast; linarith)
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq hb.le]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
    hb.le) hB) (by positivity)).trans_eq ?_
  unfold scale
  rw [mul_comm b,← mul_assoc,mul_div_mul_right _ _ hb.ne',mul_div_assoc]

theorem basic (h : Setting β ν i j) (hρ₀ : 1 ≤ ρ) (hρ : ρ ≤ 1.0001)
    (C₀ : ℝ) (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 1 ≤ R → IsRecord (double i j ν) ρ C₀ R →
      ∀ w : ℕ, 1 ≤ w → w ≤ R → ∀ (p : ℤ) (x : Site), p + (w:ℤ)/4 ≤ x 0 → x 0 ≤ p + 2*w →
      ∀ Z, Dual ν.toMeasure q Z → Measurable[past N p] Z →
        |∫ σ, Z σ * field i j ν R x σ ∂ν.toMeasure| ≤ C * scale R w := by
  have hρ' : 0 ≤ ρ := by linarith
  obtain ⟨c,C,a,n₀,hc,hi⟩ := Model.record_input h (ε := 1/10^6) (by norm_num)
    (by norm_num) hρ' (by linarith) C₀ 1125
  obtain ⟨n₁,h₁⟩ := exists_nat_ge (c*(q:ℝ)^6*(a:ℝ)^6)
  let m := 26+q
  let n := max (max 15 n₀) (max (m*q) n₁)
  have hn : 15 ≤ n := by unfold n; omega
  have hm : m*q ≤ n := by unfold n; omega
  have hn₁ : c*(q:ℝ)^6*(a:ℝ)^6 ≤ n := h₁.trans (Nat.cast_le.mpr (by unfold n; omega))
  obtain ⟨hg,hi'⟩ := hi n (by unfold n; omega)
  have hn' : 1 ≤ (n:ℝ) := by linarith [hg.base]
  let B := (n:ℝ)^(48*m+11*(m*q)) * (n:ℝ)^(2440*1)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B,hB,fun R hR hrec w hw hl p x ha hb Z hz he => ?_⟩
  have hM : 1 < (n:ℝ)^20 := one_lt_pow₀ (by linarith [hg.base]) (by decide)
  obtain ⟨J,hJ⟩ := Mirror.Merge.exists_levels hM (show 1 ≤ (w:ℝ) by exact_mod_cast hw)
  obtain ⟨hP,_,I,h₀,_⟩ := hi' R hR hrec w J _ (Nat.cast_le.mpr hl) hJ.low
    (by unfold m; exact Nat.mul_pos (by omega) (by omega)) hm
  have ht := Past.record (Z₀ := 1) h hg hP I h₀ hρ₀ (by linarith) (by norm_num) hc hJ hn₁ hm
    (by simp [m]) (by simp) (still x _ _ _ _) (zone hn ha hb) hz he fun _ _ hs => no_cost _ _ _ _ hs
  rw [stationary,Fintype.card_fin,pow_one,mul_one,prod_const_one,mul_one] at ht
  have hₚ := (Growth.profile h.state h.ne).double_pos R
  have hu : 0 < unit i j ν R := by unfold unit; positivity
  have hh := Mirror.Merge.last_power (d := 1) hn' hρ' hρ hJ
  rw [field,mean_table hz.tame hu,pow_one,abs_div,abs_of_pos (Real.sqrt_pos.mpr hu)]
  refine (div_le_div_of_nonneg_right (ht.trans ((mul_le_mul_of_nonneg_left hh
    (by positivity)).trans_eq ?_)) (Real.sqrt_nonneg _)).trans (divide hw hl hρ hₚ hB.le)
  unfold B
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin
end

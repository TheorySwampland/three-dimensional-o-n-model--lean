module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Move

/-!
# The four-segment estimate for an arbitrary terminal bound

The logarithmic gain is truncated at the number of samples. This
also covers a zero terminal bound, with no logarithm at zero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState shift translate)
open scoped Topology

namespace Move

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open WallGate

open Real (exp)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem amplitude {n x : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∃ H : ℝ, 0 ≤ H ∧ H ≤ n ∧ x ≤ exp (-H) ∧
      ∀ s : ℝ, 0 < s → exp (-(s*H)) ≤ x ^ s + exp (-(s*n)) := by
  by_cases h : x ≤ exp (-n)
  · exact ⟨n,hn,le_rfl,h,fun s _ => le_add_of_nonneg_left (Real.rpow_nonneg hx s)⟩
  have h₀ := (Real.exp_pos _).trans (lt_of_not_ge h)
  have hlog := Real.log_le_log (Real.exp_pos (-n)) (le_of_not_ge h)
  rw [Real.log_exp] at hlog
  refine ⟨-Real.log x,neg_nonneg.mpr (Real.log_nonpos hx hx'),by linarith,?_,?_⟩
  · rw [neg_neg,Real.exp_log h₀]
  · intro s _
    rw [Real.rpow_def_of_pos h₀, mul_neg, neg_neg, mul_comm s (Real.log x)]
    exact le_add_of_nonneg_right (Real.exp_pos _).le

theorem Curve.start {F : ℤ → ℝ} {M : ℝ} {n p : ℕ}
    (h : Curve n p M F) (hp : 0 < p) (hn : 0 < n) : |F 0| ≤ M := by
  obtain ⟨P,_,hb,he⟩ := h
  have hs : 0 < ((p:ℂ)/n).re := by
    rw [← Complex.ofReal_natCast n, Complex.div_ofReal_re, Complex.natCast_re]
    exact div_pos (by exact_mod_cast hp) (by exact_mod_cast hn)
  specialize hb _ hs
  rw [he p hp,sub_self,Complex.norm_real,Real.norm_eq_abs] at hb
  exact hb

private theorem terminal_gain {n x u M s C : ℝ} (hn : 0 ≤ n)
    (hM : 1 ≤ M) (hC : 1 ≤ C) (hs : 0 < s) (hu : 0 ≤ u) (hx : x ≤ M)
    (hstep : ∀ H : ℝ, 0 ≤ H → H ≤ n → u ≤ exp (-H) → x ≤ C*M*exp (-(s*H))) :
    x ≤ C*M * (u^s + exp (-(s*n))) := by
  have hm := zero_le_one.trans hM
  have hcm := mul_nonneg (zero_le_one.trans hC) hm
  rcases le_total u 1 with h|h
  · obtain ⟨H,hH,hHn,hb,he⟩ := amplitude hn hu h
    exact (hstep H hH hHn hb).trans (mul_le_mul_of_nonneg_left (he s hs) hcm)
  · exact (hx.trans (le_mul_of_one_le_left hm hC)).trans
      (le_mul_of_one_le_right hcm ((Real.one_le_rpow h hs.le).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)))

/-- A terminal amplitude of zero leaves precisely the finite-sampling
term. Large amplitudes use the original reflected square estimate. -/
theorem four_terminal (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (K T : Type) [Fintype K] [Fintype T] (L J : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n m p : ℕ, 64 ≤ m → m ≤ p → p ≤ n →
      ∀ (i : Fin 3) (b : ℤ), |b| ≤ ((L*n:ℕ):ℤ) →
      ∀ (D : K → Finset LatticeBond) (A : K → Finset Site), Pack L J n m D A →
        (∀ k, ∀ x ∈ A k, b + 4*p ≤ x i) →
      ∀ (E : T → Finset LatticeBond) (B : T → Finset Site), Pack L J n m E B →
        (∀ k, ∀ x ∈ B k, x i ≤ b) →
      ∀ f, Test n f → (∀ x ∈ box n, x i ≤ b) →
      ∀ u : ℝ, 0 ≤ u →
        (∀ v ∈ box (travel L*n), v i ≤ -(((2*L+8)*n:ℕ):ℤ) →
          |moment ν (word ν D) (f * word ν E) v| ≤ u) →
        |moment ν (word ν D) (f * word ν E) 0| ≤
          C * exp (C*((n:ℝ)/m)^2) * (u ^ (c * ((p:ℝ)/n)) + exp (-(c*p))) := by
  obtain ⟨c,C,hc,_,hs⟩ := four_bound hν ht K T L J
  obtain ⟨D,_,hr⟩ := ready hν ht K T L J
  let R := max 1 (max C D)
  have hr' : 1 ≤ R := le_max_left _ _
  have hR := zero_lt_one.trans_le hr'
  have hC : C ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hD : D ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨c,R,hc,hR,?_⟩
  intro n m p hm hmp hpn i b hb F A hA ha E B hB hy f hf hx u hu hend
  let M := exp (R*((n:ℝ)/m)^2)
  have hM : 1 ≤ M := Real.one_le_exp (by positivity)
  have hp : 0 < p := by omega
  have hn : 0 < n := by omega
  have h₁ : exp (D*((n:ℝ)/m)^2) ≤ M := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hD (sq_nonneg _))
  have h₂ : exp (C*((n:ℝ)/m)^2) ≤ M := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
  have hh : ∀ x ∈ support A, b + 4*p ≤ x i := by
    intro x hx'
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hx'
    exact ha k x hk
  have hl : ∀ y ∈ (box n : Set Site) ∪ support B, y i ≤ b := by
    rintro y (hy'|hy')
    · exact hx y hy'
    · obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hy'
      exact hy k y hk
  have h₃ := hr n m hm (hmp.trans hpn) F A hA E B hB f hf M h₁
    p hmp hpn _ _ (view_start i hmp hpn hb hh hl)
  have hstart : |moment ν (word ν F) (f * word ν E) 0| ≤ M := by
    simpa only [zero_smul,zero_add] using h₃.start hp hn
  have hpow : c * ((p:ℝ)/n) * n = c * p := by
    rw [mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast hn.ne')]
  rw [← hpow]
  apply terminal_gain (Nat.cast_nonneg n) hM hr' (by positivity) hu hstart
  intro H hH hHn hsmall
  have hx' := hs n m p hm hmp hpn i b hb F A hA ha E B hB hy f hf hx M H h₂ hH hHn
    (fun v hv hlo => (hend v hv hlo).trans (hsmall.trans
      (le_mul_of_one_le_left (Real.exp_pos _).le hM)))
  exact hx'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (zero_le_one.trans hM)) (Real.exp_pos _).le)

end Move

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse
end

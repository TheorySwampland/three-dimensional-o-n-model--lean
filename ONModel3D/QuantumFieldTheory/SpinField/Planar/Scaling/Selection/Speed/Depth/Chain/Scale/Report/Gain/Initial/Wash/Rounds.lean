module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Wash.Stage
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Wash.Iteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finitely many washing steps. The final threshold depends only on
the spatial power of the even correlation and on the radius of the
rings. Every fixed power of the scale is reached by more steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Critical Finset MeasureTheory NonGaussian Reference StatisticalMechanics Meet
open Meet.Reading (record)
open Recovery.Letter (Word)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

theorem badMass_moment (P : Pair) {t : ℝ} (ht : 0 < t) : badMass P t ≤ P.moment 2 / t^2 := by
  rw [le_div_iff₀ (pow_pos ht 2)]
  unfold badMass Pair.moment
  rw [sum_mul]
  have hn (x : P.Ω) (hx : x ∈ P.atoms) : 0 ≤ (P.p x + P.q x)/2 :=
    div_nonneg (add_nonneg (P.left x hx) (P.right x hx)) zero_le_two
  refine (sum_le_sum fun x hx => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun x hx _ => mul_nonneg (hn x hx) (pow_nonneg (abs_nonneg _) 2))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le (mem_filter.mp hx).2.le 2)
    (hn x (mem_filter.mp hx).1)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem badMass_le_one (p q : Letters A) (S : Finset Site) (t : ℝ) :
    badMass (record p q S) t ≤ 1 := by
  have h : ∑ y : ↥S → A, (entries p S y + entries q S y)/2 = 1 := by
    rw [← sum_div,sum_add_distrib,Meet.Reading.total,Meet.Reading.total]
    norm_num
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ =>
    div_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg) zero_le_two).trans_eq h

/-- A ring and its exceptional event at one step. The event is paid by
the bad masses at the next K times with the threshold raised by 2ε. -/
def Round (p q : ℕ → Letters A) (d y v C τ ε : ℝ) (n r R K M i : ℕ) : Prop :=
  ∃ (O : Set (Word A R)) (s E : ℝ), Thin (p i) (q i) r R O s E ∧ s ≤ d^τ/2 ∧
    E ≤ C*d^(5*(M:ℝ)) ∧ (chance (p i) (box R) O + chance (q i) (box R) O)/2 ≤
      C*d^(-(2*y+v+2*(τ+ε)+2*ε)) * (⨆ j : Fin (K+1),
        badMass (record (p (i+j)) (q (i+j)) (box n)) (d^(τ+2*ε))) + d^(4*(M:ℝ))

private theorem small_ring {d y v C τ ε W Q x b : ℝ} {J M : ℕ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hC : 1 ≤ C) (hM : 1 ≤ M) (hy' : y ≤ 1/4) (hb₁ : b ≤ 1) (hv : v ≤ b/20)
    (hτ : τ+2*ε ≤ b/100) (hQ : Q = C*(1-Real.log d)^J)
    (habs : 4*C^2*(1-Real.log d)^J*d^(1/2:ℝ) ≤ 1) (hW : W ≤ Q*d^2/(d^(τ+2*ε))^2)
    (hx : x/2 ≤ C*d^(-(2*y+v+2*(τ+ε)+2*ε))*W + d^(4*(M:ℝ))) : x ≤ d^(1/2:ℝ) := by
  have hl : 1 ≤ 1-Real.log d := by linarith only [Real.log_nonpos hd.le hd₁]
  have hl' : 1 ≤ (1-Real.log d)^J := one_le_pow₀ hl
  have hC₀ := zero_lt_one.trans_le hC
  have hh := Real.rpow_pos_of_pos hd (1/2:ℝ)
  have hQ₀ : 0 ≤ Q := hQ.symm ▸ by positivity
  have h₁ : C*d^(-(2*y+v+2*(τ+ε)+2*ε))*W ≤ C*Q*d := by
    have hw := mul_le_mul_of_nonneg_left hW
      (mul_nonneg hC₀.le (Real.rpow_nonneg hd.le (-(2*y+v+2*(τ+ε)+2*ε))))
    have he : d^(-(2*y+v+2*(τ+ε)+2*ε))*(d^2/(d^(τ+2*ε))^2) ≤ d := by
      rw [← Real.rpow_two d,← Real.rpow_mul_natCast hd.le,← Real.rpow_sub hd,← Real.rpow_add hd]
      refine (Real.rpow_le_rpow_of_exponent_ge hd hd₁ ?_).trans_eq (Real.rpow_one d)
      push_cast
      linarith only [hy',hb₁,hv,hτ]
    calc
      _ ≤ _ := hw
      _ = C*Q*(d^(-(2*y+v+2*(τ+ε)+2*ε))*(d^2/(d^(τ+2*ε))^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  have hs : d = d^(1/2:ℝ)*d^(1/2:ℝ) := by
    rw [← Real.rpow_add hd]
    norm_num
  have h₂ : 4*C*Q*d ≤ d^(1/2:ℝ) := by
    rw [hQ]
    calc
      _ = 4*C^2*(1-Real.log d)^J*d := by ring
      _ = 4*C^2*(1-Real.log d)^J*(d^(1/2:ℝ)*d^(1/2:ℝ)) := congrArg _ hs
      _ = (4*C^2*(1-Real.log d)^J*d^(1/2:ℝ))*d^(1/2:ℝ) := by ring
      _ ≤ 1*d^(1/2:ℝ) := mul_le_mul_of_nonneg_right habs hh.le
      _ = _ := one_mul _
  have h₃ : 4*d ≤ d^(1/2:ℝ) := by
    refine le_trans ?_ h₂
    refine mul_le_mul_of_nonneg_right ?_ hd.le
    have : 1 ≤ C*Q := by
      rw [hQ]
      exact one_le_mul_of_one_le_of_one_le hC (one_le_mul_of_one_le_of_one_le hC hl')
    linarith only [this]
  have h₄ : d^(4*(M:ℝ)) ≤ d := by
    refine (Real.rpow_le_rpow_of_exponent_ge hd hd₁ ?_).trans_eq (Real.rpow_one d)
    have : (1:ℝ) ≤ M := by exact_mod_cast hM
    linarith only [this]
  linarith only [hx,h₁,h₂,h₃,h₄]

theorem wash_rounds : ∃ γ : ℝ, 2 < γ ∧ γ < 3 ∧ ∀ y v : ℝ, 0 < y → y ≤ 1/4 → v ≤ (γ-2)*y/20 →
    ∀ (C ε : ℝ) (J M m : ℕ), 1 ≤ C → 0 ≤ ε → 1 ≤ M → 4*(M:ℝ) ≤ (γ-2)*y/4*m →
    2*ε*m ≤ (γ-2)*y/200 → ∃ δ > (0:ℝ), δ ≤ 1 ∧
      ∀ ν : ProbabilityMeasure Ω, IsFreeBoundaryState betaChi ν →
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] (e : A ≃ A)
        (p q : ℕ → Letters A) (d : ℝ) (n r R K : ℕ), 0 < d → d ≤ δ →
        (∀ i ≤ m*K, Read ν e (p i) ∧ Read ν e (q i)) →
        1 ≤ n → n ≤ r → (2*(n:ℝ)+1)^3 ≤ C*(1-Real.log d)^J → d^(-y) ≤ 2*(r:ℝ)+1 →
        (∀ i ≤ m*K, (record (p i) (q i) (box n)).moment 2 ≤ C*(1-Real.log d)^J*d^2) →
        (∀ t < m, ∀ i ≤ t*K,
          Round p q d y v C ((γ-2)*y/200+2*ε*(t:ℝ)) ε n r R K M i) →
        badMass (record (p 0) (q 0) (box n)) (d^((γ-2)*y/200)) ≤ d^(2*M) := by
  obtain ⟨γ,hγ,hγ',h⟩ := wash_stage
  refine ⟨γ,hγ,hγ',?_⟩
  intro y v hy hy' hv C ε J M m hC hε hM hpay hεm
  let b := (γ-2)*y
  have hb : 0 < b := mul_pos (by linarith only [hγ]) hy
  have hb₁ : b ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (show γ-2 ≤ 1 by linarith only [hγ']) hy.le
    unfold b
    linarith only [this,hy']
  obtain ⟨δ₁,hδ₁,hδ₁',hw⟩ := h y v hy hb₁ hv C J M hC hM
  obtain ⟨δ₂,hδ₂,_,ha⟩ := absorb_log (4*C^2) J (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨δ₃,hδ₃,_,hc⟩ := absorb_log 2 0 (show 0 < b/4 by positivity)
  refine ⟨min (min δ₁ (1/4)) (min δ₂ δ₃),by positivity,
    (min_le_left _ _).trans ((min_le_left _ _).trans hδ₁'),?_⟩
  intro ν hν A _ _ _ e p q d n r R K hd hdδ hread hn hnr hlog hr hmom hround
  have hd₁ := hdδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hd₂ := hdδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hd₃ : d ≤ 1 := hd₂.trans (by norm_num)
  have ht := hc d hd (hdδ.trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [pow_zero,mul_one] at ht
  let B (i : ℕ) (u : ℝ) := badMass (record (p i) (q i) (box n)) (d^u)
  have hB₀ (i : ℕ) (u : ℝ) : 0 ≤ B i u := sum_nonneg fun y _ =>
    div_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg) zero_le_two
  refine wash_iteration (c := b/4) (τ := b/200) (ε := ε) (m := m) (J := K) hd hd₂ hM
    (by linarith only [ht]) hpay B (fun i u => badMass_le_one _ _ _ _) fun t htm i hi => ?_
  have hle {j : ℕ} (hj : j ≤ K) : i+j ≤ m*K := by
    have h₁ : (t+1)*K ≤ m*K := Nat.mul_le_mul_right K htm
    rw [Nat.add_mul,one_mul] at h₁
    omega
  have hi' : i ≤ m*K := hle (j := 0) (Nat.zero_le K)
  have htm' : 2*ε*((t:ℝ)+1) ≤ b/200 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hεm
    exact_mod_cast htm
  have hε₂ : (b/200+2*ε*(t:ℝ))+2*ε ≤ b/100 := by linarith only [htm']
  have hcast : b/200+2*ε*((t+1:ℕ):ℝ) = (b/200+2*ε*(t:ℝ))+2*ε := by push_cast; ring
  obtain ⟨O,s,E,hthin,hs,hE,harea⟩ := hround t htm i hi
  let W := ⨆ j : Fin (K+1), badMass (record (p (i+j)) (q (i+j)) (box n))
    (d^((b/200+2*ε*(t:ℝ))+2*ε))
  have hW : 0 ≤ W := Real.iSup_nonneg fun j => hB₀ _ _
  have hW' : W ≤ C*(1-Real.log d)^J*d^2/(d^((b/200+2*ε*(t:ℝ))+2*ε))^2 := ciSup_le fun j =>
    (badMass_moment _ (Real.rpow_pos_of_pos hd _)).trans (div_le_div_of_nonneg_right
      (hmom _ (hle (Nat.le_of_lt_succ j.isLt))) (sq_nonneg _))
  have hO : chance (p i) (box R) O + chance (q i) (box R) O ≤ d^(1/2:ℝ) :=
    small_ring hd hd₃ hC hM hy' hb₁ hv hε₂ rfl
      (ha d hd (hdδ.trans ((min_le_right _ _).trans (min_le_left _ _)))) hW' harea
  have hf := hw ν hν e (p i) (q i) (hread i hi').1 (hread i hi').2 d hd hd₁
    (b/200+2*ε*(t:ℝ)) ε (by positivity) hε hε₂ n r R hn hnr hlog hr O s E W hthin hs hE hW
    (by linarith only [hO,chance_nonneg (q i) O]) (by linarith only [hO,chance_nonneg (p i) O]) harea
  rw [hcast]
  refine hf.trans_eq ?_
  congr 1
  rw [← Real.rpow_natCast]
  push_cast
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end

module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Short.Result

/-! One common allowance for the absolute, two-label and two isolation estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Total

open Finset

open MeasureTheory Position Sampling
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site}
  {F : Finset (Fin f)} {S : Finset (Fin n)} {c : Fin 3}
  {l d J o m u q : ℕ} {s η P C L X Y : ℝ}

open Short
variable {β τ δ κ Q U V C' δ' : ℝ} {q' t : ℕ}

def bound (C δ X P ε η : ℝ) (m t : ℕ) :=
  allowance C δ X (P * X^(C*(ε+η))) (X^C) m t

theorem mono (hX : 1 ≤ X) (hC : C ≤ C') (hd : δ' ≤ δ) (hP : 1 ≤ P) (hp : P ≤ Q)
    (he : 0 ≤ ε + η) (m t : ℕ) :
    bound C δ X P ε η m t ≤ bound C' δ' X Q ε η m t :=
  Rough.allowance_mono hX hC hd hP hp he m t

theorem twice (hX : 1 ≤ X) (hP : 1 ≤ P) (hm : 0 < m) (C δ ε η : ℝ) (t : ℕ) :
    bound C δ X P ε η m t + bound C δ X P ε η m t ≤ bound C δ X (2*P) ε η m t := by
  have hv : 0 ≤ rare C δ X m := by unfold rare; split <;> positivity
  have hu : 0 ≤ bound C δ X P ε η m t := by unfold bound allowance; positivity
  have hl := le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) hm.ne'
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right hl hu).trans_eq ?_
  unfold bound allowance
  rw [← mul_assoc,← mul_pow]
  ring

theorem short (hX : 1 ≤ X) (hC : 16000 ≤ C) (hP : 1 ≤ P)
    (he : 0 ≤ ε + η) (hm : m ≤ 2) (δ : ℝ) (t : ℕ) :
    price P X ε η m ≤ bound C δ X P ε η m t := by
  have hc : 0 ≤ C := by linarith
  rw [bound,allowance,rare,ite_eq_right (not_lt.2 hm),mul_one,price]
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hX (mul_le_mul_of_nonneg_right hC he)) (by positivity : 0 ≤ P))
    _).trans ?_
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (Real.one_le_rpow hX hc))

theorem tiny (hX : 1 ≤ X) (hC : 0 ≤ C) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hP : 1 ≤ P) (hp : 392*P ≤ Q) (he : 0 ≤ ε+η) (m t : ℕ) :
    Strong.tiny P X m ≤ bound C δ X Q ε η m t := by
  have hQ : 1 ≤ Q := by linarith
  have h₁ : -(m:ℝ) ≤ (C*(ε+η)-δ)*m + C*t := by
    have h₂ := mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α := ℝ) m)
    have h₃ : 0 ≤ C*(ε+η)*m := by positivity
    have h₄ : 0 ≤ C*t := by positivity
    linarith
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity) hp _)
    (Real.rpow_le_rpow_of_exponent_le hX h₁) (by positivity) (by positivity)).trans
    (Rough.allowance_lower hX hC hd hQ m t)

theorem rough (hX : 1 ≤ X) (hP : 1 ≤ P) (hs : s ≤ 1)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hC : 8000*(q:ℝ)+1 ≤ C) (hm : m ≤ q*t) :
    (P * X^(Rough.exponent s ε η))^m * X^t ≤ bound C δ X P ε η m t := by
  have hx := zero_lt_one.trans_le hX
  have hC₀ : 0 ≤ C := by linarith [Nat.cast_nonneg (α := ℝ) q]
  have h₁ : Rough.exponent s ε η + δ ≤ 8000 := by unfold Rough.exponent; linarith
  have h₂ : (m:ℝ) ≤ q*t := by exact_mod_cast hm
  have h₃ : Rough.exponent s ε η * m + (t:ℝ) ≤ (C*(ε+η)-δ)*m + C*t := by
    have hh : 0 ≤ C*(ε+η)*m := by positivity
    linarith [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) m),
      mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (α := ℝ) t)]
  rw [mul_pow,mul_assoc,← Real.rpow_mul_natCast hx.le,← Real.rpow_natCast X t,← Real.rpow_add hx]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX h₃)
    (by positivity)).trans (Rough.allowance_lower hX hC₀ hd hP m t)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Total
end

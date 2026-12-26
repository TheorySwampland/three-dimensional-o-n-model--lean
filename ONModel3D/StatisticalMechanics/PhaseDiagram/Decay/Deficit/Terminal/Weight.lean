module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Ordinary

/-! Per-slot prices for the perturbation estimates. A sufficiently high inverse power
in a block absorbs the count of partitions independently of its order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset Table.Partition

variable {J : Type} [DecidableEq J] {r b : ℕ} {A T : Finset J} {C g d z : ℝ}

def price (r : ℕ) (g C : ℝ) (T : Finset J) (i : J) : ℝ :=
  g * if i ∈ T then (r:ℝ)^C else 1

theorem price_nonneg (hg : 0 ≤ g) (C : ℝ) (T : Finset J) (i : J) :
    0 ≤ price r g C T i := by unfold price; split <;> positivity

theorem price_prod (r : ℕ) (g C : ℝ) (T A : Finset J) :
    ∏ i ∈ A, price r g C T i = g^#A * (r:ℝ)^(C*#(A ∩ T)) := by
  have e : A.filter (· ∈ T) = A ∩ T := by ext; simp
  rw [show (fun i => price r g C T i) = fun i => g * if i ∈ T then (r:ℝ)^C else 1 from rfl,
    prod_mul_distrib,prod_const,← prod_filter,e,prod_const,
    Real.rpow_mul_natCast (Nat.cast_nonneg r)]

theorem price_scale (s : ℝ) (r : ℕ) (g C : ℝ) (T : Finset J) :
    (fun i => s * price r g C T i) = price r (s*g) C T := by
  ext i
  exact (mul_assoc _ _ _).symm

theorem price_lower (hr : 1 ≤ r) (hg : 2 ≤ g) (C : ℝ) (T A : Finset J) :
    (r:ℝ)^(-(#A:ℝ) + C*#(A ∩ T)) ≤ ∏ i ∈ A, price r g C T i / (2*r) := by
  have hr₀ : (0:ℝ) < r := Nat.cast_pos.mpr hr
  rw [prod_div_distrib,prod_const,price_prod r,Real.rpow_add hr₀,Real.rpow_neg hr₀.le,
    Real.rpow_natCast,mul_comm (g^#A),mul_div_assoc,mul_comm _ ((r:ℝ)^_)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← inv_pow,← div_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [le_div_iff₀ (by positivity),mul_left_comm,inv_mul_cancel₀ hr₀.ne',mul_one]
  exact hg

theorem pure_price (hr : 1 ≤ r) (hb : 1 ≤ b) (h₃ : b ≤ 3)
    (h : d + ((b:ℝ)-1)/2 ≤ z*b) :
    486 * (r:ℝ)^d * (2*(r:ℝ))^(((b:ℝ)-1)/2) ≤ (1000 * (r:ℝ)^z)^b := by
  have hr₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hbb : (b:ℝ) ≤ 3 := by exact_mod_cast h₃
  have h₂ : (2:ℝ)^(((b:ℝ)-1)/2) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) (by linarith : ((b:ℝ)-1)/2 ≤ 1)
  have h₁ : 486 * ((2:ℝ)^(((b:ℝ)-1)/2)) ≤ 1000^b :=
    (show _ ≤ (1000:ℝ) by linarith).trans (le_self_pow₀ (by norm_num) (by omega))
  rw [Real.mul_rpow (by norm_num) hr₀.le,mul_pow]
  have he : (r:ℝ)^d * (r:ℝ)^(((b:ℝ)-1)/2) ≤ ((r:ℝ)^z)^b := by
    rw [← Real.rpow_add hr₀,← Real.rpow_mul_natCast hr₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hr₁ h
  exact (le_of_eq (by ring)).trans (mul_le_mul h₁ he (by positivity) (by positivity))

theorem pure_op (hr : 2 ≤ r) (hd : 0 ≤ d) :
    (r:ℝ)^(-200:ℝ) ≤ (r:ℝ)^d * (2*(r:ℝ))^(-100:ℝ) := by
  have hr₁ : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ : (0:ℝ) < r := by linarith
  have he := Real.one_le_rpow (show (1:ℝ) ≤ r by linarith) hd
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) he)
  rw [show (-200:ℝ) = 2 * (-100) by norm_num,Real.rpow_mul hr₀.le]
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
  norm_num
  nlinarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end

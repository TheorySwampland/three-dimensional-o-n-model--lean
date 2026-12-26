module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Seed

/-! The column radius and the pair radius, positive/single.md. The rank bounds only require a
lower bound on the record radius, imposed after the observation scale has been chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Filter

def thickness (n : ℕ) : ℝ := (n:ℝ) ^ (-(1/2 : ℝ))

def radius (κ : ℝ) (n : ℕ) : ℝ := (n:ℝ) ^ (-(κ/1000))

def pairRadius (κ : ℝ) (n : ℕ) : ℝ := radius κ n / 4

def depth (κ b : ℝ) (n : ℕ) : ℝ := ((n:ℝ)^κ)^b

def tiny (κ b : ℝ) (n : ℕ) : ℝ := Real.exp (-depth κ b n)

def reserve (κ b : ℝ) (n : ℕ) : ℝ := Real.exp (-depth κ b n / 2)

variable {A κ n₀ b : ℝ} {n R : ℕ}

theorem thickness_pos (hn : 1 ≤ n) : 0 < thickness n := by
  have : 0 < n := hn
  unfold thickness
  positivity

theorem thickness_le (hn : 1 ≤ n) : thickness n ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)

theorem thickness_ge (hn : 1 ≤ n) (hR : n ≤ R) : 1/(R:ℝ) ≤ thickness n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine (one_div_le_one_div_of_le (by linarith : (0:ℝ) < n) (Nat.cast_le.mpr hR)).trans ?_
  rw [one_div,← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)

theorem radius_pos (κ : ℝ) (hn : 1 ≤ n) : 0 < radius κ n := by
  have : 0 < n := hn
  unfold radius
  positivity

theorem radius_le (hκ : 0 < κ) (hn : 1 ≤ n) : radius κ n ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)

theorem pair_pos (κ : ℝ) (hn : 1 ≤ n) : 0 < pairRadius κ n := div_pos (radius_pos κ hn) (by norm_num)

theorem pair_le (hκ : 0 < κ) (hn : 1 ≤ n) : pairRadius κ n ≤ 1 := by
  unfold pairRadius
  linarith [radius_le hκ hn]

theorem order_floor (hκ : 0 < κ) : ∀ᶠ n : ℕ in atTop,
    ∀ r ≥ firstOrder κ n, (r:ℝ)^(-0.03:ℝ) ≤ pairRadius κ n := by
  have hx : 0 < κ * 0.03 - κ/1000 := by linarith
  filter_upwards [eventually_ge_atTop 1,((tendsto_rpow_atTop hx).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 4] with n hn hx r hr
  have h₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have h₁ : (n:ℝ)^κ ≤ r := (Nat.le_ceil _).trans (Nat.cast_le.mpr hr)
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) h₁ (by norm_num :
    (-0.03:ℝ) ≤ 0)).trans ?_
  rw [pairRadius,radius,← Real.rpow_mul h₀.le,le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  change (4:ℝ) ≤ (n:ℝ) ^ (κ * 0.03 - κ/1000) at hx
  refine (mul_le_mul_of_nonneg_left hx (by positivity :
    0 ≤ (n:ℝ)^(κ * (-0.03)))).trans_eq ?_
  rw [← Real.rpow_add h₀]
  congr 1
  ring

theorem ratio_small {c : ℝ} (hk : κ/1000 < c/2) :
    Tendsto (fun n : ℕ => thickness n ^ c / pairRadius κ n) atTop (nhds 0) := by
  have h : 0 < c/2 - κ/1000 := by linarith
  have ht := ((tendsto_rpow_neg_atTop h).comp tendsto_natCast_atTop_atTop).mul_const 4
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  change (n:ℝ)^(-(c/2 - κ/1000)) * 4 = _
  rw [thickness,pairRadius,radius,← Real.rpow_mul hn'.le,div_div_eq_mul_div, mul_div_right_comm,
    ← Real.rpow_sub hn']
  congr 2
  ring

theorem first_large (hκ : 0 < κ) : Tendsto (firstOrder κ) atTop atTop := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)^κ) atTop atTop :=
    (tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [h.eventually_ge_atTop (a:ℝ)] with n hn
  exact Nat.cast_le.mp (hn.trans (Nat.le_ceil _))

theorem last_large (hA : 0 ≤ A) : Tendsto (lastOrder A) atTop atTop :=
  first_large (by positivity : 0 < 1/(A+1))

/-- The bound on every dyadic rank required by the insertion estimates. -/
theorem last_rank (hA : 0 ≤ A) : ∀ᶠ R : ℕ in atTop,
    ((lastOrder A R:ℝ)+7) ^ (A/2) ≤ R+1 := by
  have h : 0 < 1 / (A+1) := by positivity
  filter_upwards [eventually_ge_atTop 1,((tendsto_rpow_atTop h).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 8] with R hR hr
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hx : (8:ℝ) ≤ (R:ℝ)^(1/(A+1)) := hr
  have h₁ : (lastOrder A R:ℝ) < (R:ℝ)^(1/(A+1)) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h₂ : (lastOrder A R:ℝ) + 7 ≤ ((R:ℝ)^(1/(A+1)))^2 := by nlinarith
  refine (Real.rpow_le_rpow (by positivity) h₂ (by positivity : 0 ≤ A/2)).trans ?_
  rw [← Real.rpow_two,← Real.rpow_mul (by positivity),← Real.rpow_mul (by positivity)]
  refine le_trans ?_ (show (R:ℝ) ≤ R+1 by linarith)
  conv_rhs => rw [← Real.rpow_one (R:ℝ)]
  exact Real.rpow_le_rpow_of_exponent_le hR' (by
    rw [one_div,inv_mul_le_iff₀ (by positivity : 0 < A+1)]
    linarith)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end

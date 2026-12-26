module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Shape.Cost

/-! Absorb the polynomial loss per exceptional slot. Below a fixed fraction it fits
in the spare exponent, and beyond it the shape weight beats every such loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Far

open Finset Filter

variable {J : Type} [Fintype J] {a κ s A C d u : ℝ} {p : ℤ} {R L r m n : ℕ}

def allowance (r m : ℕ) (C : ℝ) : ℝ :=
  (r:ℝ)^((0.01:ℝ)*r - C*(m+1))

theorem allowance_nonneg : 0 ≤ allowance r m C := Real.rpow_nonneg (Nat.cast_nonneg _) _

def factor {D : Finset Site} (A : ℝ) (L R r : ℕ) (p : ℤ) (x : J → ↥D) : ℝ :=
  Real.sqrt (Real.exp (-(Shape.costFrom A L R (Cap.base A R r p)
    (fun i => ((x i).val 0).toNat) / R)))

theorem factor_sq {D : Finset Site} (x : J → ↥D) :
    factor A L R r p x ^ 2 = Real.exp (-(Shape.costFrom A L R (Cap.base A R r p)
      (fun i => ((x i).val 0).toNat) / R)) := Real.sq_sqrt (Real.exp_pos _).le

/-- The uniform estimate needed before summing over assignments of exceptional slots. -/
def Absorbs (D : Finset Site) (A C : ℝ) (L R r : ℕ) (p : ℤ) : Prop :=
  ∀ (J : Type) [Fintype J], Fintype.card J ≤ r → ∀ (T : Finset J) (x : J → ↥D),
    (∀ a ∈ T, (x a).val ∈ outer D A R r p) →
      factor A L R r p x ^ 2 ≤ allowance r T.card C

theorem allowance_small (hr : 1 ≤ r) (hC : 0 ≤ C) (hd : C*d ≤ 0.005)
    (hc : C ≤ 0.005*r) (hm : (m:ℝ) ≤ d*r) : 1 ≤ allowance r m C := by
  refine Real.one_le_rpow (by exact_mod_cast hr) ?_
  nlinarith [mul_le_mul_of_nonneg_left hm hC,
    mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) r)]

theorem allowance_big (hr : 1 ≤ r) (hC : 0 ≤ C) (hm : m ≤ r) (hd : 0 < d)
    (hc : 2*C/d^A*Real.log r ≤ r) (hu : d^A*(r:ℝ)^2 ≤ u) :
    Real.exp (-u) ≤ allowance r m C := by
  have hp : 0 < d^A := Real.rpow_pos_of_pos hd _
  have hr₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hm' := (Nat.cast_le (α := ℝ)).mpr hm
  have hl := Real.log_nonneg hr₁
  rw [div_mul_eq_mul_div,div_le_iff₀ hp] at hc
  have h₀ : C*(m+1) - 0.01*r ≤ 2*C*r := by nlinarith
  rw [allowance,Real.rpow_def_of_pos hr₀,Real.exp_le_exp]
  have h₁ := mul_le_mul_of_nonneg_left h₀ hl
  have h₂ := mul_le_mul_of_nonneg_right hc hr₀.le
  linarith

theorem absorbs (hA : 10 ≤ A) (hκ : κ ≤ a/(A+1)) (hC : 0 ≤ C) :
    ∀ᶠ r : ℕ in atTop, ∀ (n : ℕ), 1 ≤ n → ∀ (R : ℕ) (s : ℝ) (p : ℤ),
      Region s ((n:ℝ)^(-a)) A R r p →
      Absorbs (slab s ((n:ℝ)^(-a)) R) A C (firstOrder κ n) R r p := by
  let d := 0.005/(C+1)
  have hd : 0 < d := by unfold d; positivity
  have hd' : C*d ≤ 0.005 := by
    rw [show d = 0.005/(C+1) from rfl,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  filter_upwards [late_first hA hκ hd,
    Screen.late_log (2*C/d^A) (by norm_num : (0:ℝ) < 1),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (200*C)]
    with r hf hc hr n hn R s p h J _ hj T x hx
  rw [factor_sq]
  by_cases ht : (#T:ℝ) ≤ d*r
  · refine le_trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (div_nonneg ?_ (Nat.cast_nonneg _)))) (allowance_small h.order hC hd' (by linarith) ht)
    exact sum_nonneg fun _ _ => Shape.load_nonneg _ _ _
  have hr₀ := zero_lt_one.trans_le h.order'
  have ht₀ : (0:ℝ) < #T := (mul_pos hd hr₀).trans (lt_of_not_ge ht)
  have ht' := card_pos.mp (Nat.cast_pos.mp ht₀)
  obtain ⟨j,hj'⟩ := ht'
  have hm : d*r ≤ #T := le_of_not_ge ht
  have hl := hf n hn #T hm (outer_width h (hx j hj'))
  rw [Real.rpow_one] at hc
  exact allowance_big h.order hC ((card_le_univ T).trans hj) hd hc
    ((far_lower h.order (by linarith) hd.le hm).trans (cost_outer h ⟨j,hj'⟩ hl hx))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Far
end

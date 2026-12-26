module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Low.Fine
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Slice.Size

/-! One interval gains the square root of its width in the predicted Appell tables.
At the last order, the same statement follows from the lattice dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open MeasureTheory Finset Filter
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {A s w u B : ℝ} {k R r q : ℕ} {p t : ℤ}

theorem full_raw (h : Setting β ν i j) (hY : 1 ≤ unit i j ν R) (hq : 1 ≤ q)
    (hR : 1 ≤ R) (hr : 216 ≤ r) (hk : k ≤ 2*r) (S : Fin k → Finset Site)
    (hs : ∀ a, S a ⊆ slab s w R) :
    rect S (forecast i j ν R q p) ≤ ((R:ℝ)^3 * (r:ℝ)^3)^k := by
  have ht : #(Fintype.piFinset S) ≤ (#(slab s w R))^k := by
    rw [Fintype.card_piFinset]
    refine (Finset.prod_le_prod fun a _ => card_le_card (hs a)).trans_eq ?_
    rw [prod_const,card_univ,Fintype.card_fin]
  have hv (x : Fin k → Site) : forecast i j ν R q p x ^ 2 ≤ ((2 * (k:ℝ)^2)^k)^2 :=
    pow_le_pow_left₀ (forecast_nonneg _) (forecast_one h hY hq x) _
  have h₀ : (1:ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : (216:ℝ) ≤ r := by exact_mod_cast hr
  have h₂ : (k:ℝ) ≤ 2*r := by exact_mod_cast hk
  have h₃ : (#(slab s w R):ℝ) ≤ 27*(R:ℝ)^3 := by
    rw [← Fintype.card_coe]
    exact Slice.count_real hR
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  refine (sum_le_card_nsmul _ _ _ (fun x _ => hv x)).trans ?_
  rw [nsmul_eq_mul]
  have hm : (#(Fintype.piFinset S):ℝ) ≤ (27*(R:ℝ)^3)^k :=
    (show (#(Fintype.piFinset S):ℝ) ≤ (#(slab s w R):ℝ)^k by exact_mod_cast ht).trans
      (pow_le_pow_left₀ (by positivity) h₃ _)
  refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ ((2 * (k:ℝ)^2)^k)^2)).trans ?_
  have he : (27*(R:ℝ)^3)^k * (2 * (k:ℝ)^2)^k ≤ ((R:ℝ)^3 * (r:ℝ)^3)^k := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h₄ : (k:ℝ)^2 ≤ (2*(r:ℝ))^2 := by gcongr
    have h₅ : 27 * (2 * (k:ℝ)^2) ≤ (r:ℝ)^3 := by
      nlinarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (r:ℝ))]
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left h₅ (by positivity))
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) he 2)
  rw [mul_pow _ _ 2]
  have hp : 1 ≤ (27*(R:ℝ)^3)^k :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h₀))
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ hp two_ne_zero) (by positivity)

theorem last_price (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hR : 1 ≤ R) (hj : lastOrder A R ≤ r) (hu : 1/(R:ℝ) ≤ u) (hu' : u ≤ 1) :
    ((R:ℝ)^3 * (r:ℝ)^3)^k ≤ (r:ℝ)^((B + 5*(A+2))*k) * Real.sqrt u := by
  have hr₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hr₀ := zero_lt_one.trans_le hr₁
  have hR' : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have hu₀ := (by positivity : (0:ℝ) < 1/R).trans_le hu
  have hl : 1 / ((r:ℝ)^(A+1)) ≤ Real.sqrt u :=
    ((one_div_le_one_div_of_le hR' (last_ge hA hj)).trans hu).trans
      (Real.le_sqrt_of_sq_le (by nlinarith))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ (r:ℝ)^((B + 5*(A+2))*k)))
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hR'.le (last_ge hA hj) 3) (by positivity : 0 ≤ (r:ℝ)^3)) k).trans ?_
  rw [← Real.rpow_mul_natCast hr₀.le,← Real.rpow_natCast (r:ℝ) 3,← Real.rpow_add hr₀,
    ← Real.rpow_mul_natCast hr₀.le,← div_eq_mul_one_div,← Real.rpow_sub hr₀]
  refine Real.rpow_le_rpow_of_exponent_le hr₁ ?_
  push_cast
  nlinarith

def Price (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (A : ℝ) (R r q : ℕ) (p : ℤ) (S : Finset Site) (B : ℝ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ 2*r → ∀ X : Fin k → Finset Site,
    (∀ a, X a ⊆ ahead S A R r p) →
      ∀ (t : ℤ) (u : ℝ), 1/R ≤ u → u ≤ 1 → ∀ a, (∀ x ∈ X a, x 0 ∈ levels t u R) →
        rect X (forecast i j ν R q p) ≤ (r:ℝ)^(B*k) * Real.sqrt u

theorem Full.price (h : Full i j ν A R r q B) (hs : Setting β ν i j) (hq : 1 ≤ q)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 216 ≤ r) (hR : 16 ≤ R) (hY : 1 ≤ unit i j ν R)
    (hw : w ≤ 1/8) (hp : Possible (slab s w R) A R r p) :
    Price i j ν A R r q p (slab s w R) (B + 5*(A+2)) := by
  intro k hk hk' X hX t u hu hu' a ha
  have hr₁ : 1 ≤ r := by omega
  have hr₂ : (216:ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ := Nat.cast_pos (α := ℝ) |>.mpr hr₁
  have hR₁ : 1 ≤ R := by omega
  by_cases hj : r < lastOrder A R
  swap
  · exact (full_raw hs hY hq hR₁ hr hk' X fun j => (hX j).trans (filter_subset _ _)).trans
      (last_price hA hB hr₁ hk hR₁ (le_of_not_gt hj) hu hu')
  have hu₀ := (by positivity : (0:ℝ) ≤ 1/R).trans hu
  refine (forecast_band (Growth.reflected hs.state).1 hq hA hr₁ hw hR hp hj X hX hu₀ a ha).trans ?_
  refine (mul_le_mul_of_nonneg_left (h p k hk hk') (Real.sqrt_nonneg _)).trans ?_
  rw [Real.sqrt_mul hu₀,mul_assoc,mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have h₁ : 1 ≤ 64*(r:ℝ)^(A+1) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_rpow (by linarith) (by linarith))
  have h₂ : Real.sqrt (64*(r:ℝ)^(A+1)) ≤ (r:ℝ)^(A+2) := by
    refine (Real.sqrt_le_iff.mpr ⟨(zero_le_one.trans h₁),le_self_pow₀ h₁ two_ne_zero⟩).trans ?_
    rw [show A+2 = A+1+1 by ring,Real.rpow_add_one hr₀.ne' (A+1),mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (r:ℝ)^(B*k))).trans ?_
  rw [← Real.rpow_add hr₀]
  have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end

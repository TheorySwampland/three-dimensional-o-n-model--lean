module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction.Pair

/-! Read the first three cumulant differences by testing in their own normalized
directions. Proper blocks cost less than the gap between the exponents. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction

open Finset Table.Partition Table.Symmetric Filter

variable {V Ω : Type} [Fintype V] {b r : ℕ} {L : (Fin b → V) → ℝ}
    {E H E₀ : (Ω → ℝ) → ℝ} {Q : V → Ω → ℝ}

/-- The target exponents of the ordinary differences. -/
def limit (b : ℕ) : ℝ := if b = 1 then 0.33 else if b = 2 then 0.15 else 0

theorem limit_range (b : ℕ) : 0 ≤ limit b ∧ limit b ≤ 1 := by
  unfold limit; split_ifs <;> norm_num

theorem slope_gap (hb : 1 ≤ b) (hb' : b ≤ 3) :
    Contract.slope b + 0.02 ≤ limit b - 0.01 := by
  interval_cases b <;> norm_num [limit,Contract.slope,Contract.gain]

theorem threshold (hr : 1 ≤ r) (hr' : 2 ≤ (r:ℝ)^(0.01:ℝ))
    (hb : 1 ≤ b) (hb' : b ≤ 3) :
    (r:ℝ)^(Contract.slope b+0.02) + (r:ℝ)^(-140:ℝ) ≤ (r:ℝ)^(limit b) := by
  have hr₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ := zero_lt_one.trans_le hr₁
  refine (add_le_add (Real.rpow_le_rpow_of_exponent_le hr₁ (slope_gap hb hb'))
    (Real.rpow_le_rpow_of_exponent_le hr₁ (show (-140:ℝ) ≤ limit b-0.01 by
      linarith [(limit_range b).1]))).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right hr' (by positivity : 0 ≤ (r:ℝ)^(limit b-0.01))).trans_eq ?_
  rw [← Real.rpow_add hr₀]
  congr 1
  ring

def normal (L : (Fin b → V) → ℝ) (x : Fin b → V) : ℝ := (size L)⁻¹ * L x

theorem normal_eval (h : 0 < size L) : |∑ x, normal L x * L x| = size L := by
  simp only [normal,mul_assoc,← sq,← mul_sum,← size_sq]
  rw [sq,inv_mul_cancel_left₀ h.ne',abs_of_pos h]

theorem normal_direction (hb : 1 ≤ b) (hb' : b ≤ 3) (hs : IsSymmetric L)
    (ho : 2 ≤ b → ∃ a, OpBound a L ((r:ℝ)^(-150:ℝ)))
    (h : 1 ≤ size L) : Contract.Direction r (normal L) := by
  have h₀ := zero_lt_one.trans_le h
  refine ⟨hb,hb',?_,fun π x => congrArg ((size L)⁻¹ * ·) (hs π x),?_⟩
  · unfold normal
    rw [size_const_mul (by positivity),inv_mul_cancel₀ h₀.ne']
  · intro hb₂
    obtain ⟨a,ha⟩ := ho hb₂
    refine ⟨a,fun u v => ?_⟩
    have he (x y) :
        Tensor.slot a (normal L) x y * u x * v y =
          (size L)⁻¹ * (Tensor.slot a L x y * u x * v y) := by
      simp only [Tensor.slot,normal,mul_assoc]
    simp_rw [he,← mul_sum]
    rw [abs_mul,abs_of_pos (by positivity : 0 < (size L)⁻¹)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ h)).trans (ha _ _)


/-- The square and operator estimates of the ordinary low differences. -/
structure Ordinary (r : ℕ) (E₀ E H : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) : Prop where
  bound : ∀ b : ℕ, 1 ≤ b → b ≤ 3 →
    size (delta (J := Fin b) E₀ H Q (fun x => E (Q x))) ≤ (r:ℝ)^limit b
  small : ∀ b : ℕ, 2 ≤ b → b ≤ 3 → ∃ a : Fin b,
    OpBound a (delta E₀ H Q (fun x => E (Q x))) ((r:ℝ)^(-150:ℝ))

theorem ordinary (hr : 3 ≤ r) (hr' : 2 ≤ (r:ℝ)^(0.01:ℝ))
    (hH : LinearOn H Q) (hone : H (fun _ => 1) = 1)
    (ht : Contract.Tested r E₀ E H Q)
    (ho : ∀ b : ℕ, 2 ≤ b → b ≤ 3 → ∃ a : Fin b,
      OpBound a (delta E₀ H Q (fun x => E (Q x))) ((r:ℝ)^(-150:ℝ))) :
    Ordinary r E₀ E H Q := by
  refine ⟨?_,ho⟩
  have hr₁ : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
  intro hb hb'
  let L := delta (J := Fin b) E₀ H Q (fun x => E (Q x))
  have hn : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  have hl : 1 ≤ (r:ℝ)^limit b := Real.one_le_rpow hr₁ (limit_range b).1
  by_cases h : size L ≤ (r:ℝ)^limit b
  · exact h
  have h₁ := hl.trans (le_of_not_ge h)
  have hL : Contract.Direction r (normal L) :=
    normal_direction hb hb' delta_symmetric (fun h => ho _ h hb') h₁
  have hp := read_direction (E := E₀) (u := fun x => E (Q x)) hr hH hone hL
    (fun k hk hkb => (ih k hkb hk (by omega)).trans
      (Real.rpow_le_self_of_one_le hr₁ (limit_range k).2))
  rw [← normal_eval (L := L) (zero_lt_one.trans_le h₁)]
  exact hp.trans ((add_le_add (ht b _ hL) le_rfl).trans (threshold (by omega) hr' hb hb'))


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction
end

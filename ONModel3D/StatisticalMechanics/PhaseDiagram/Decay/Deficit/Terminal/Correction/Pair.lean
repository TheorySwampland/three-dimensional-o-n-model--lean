module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction.Size

/-! Contraction against one proper block. Since there are at most three slots, the
operator hypothesis on the test controls either division. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction

open Finset Table.Partition Table.Symmetric

variable {J V Ω : Type} [Fintype J] [DecidableEq J] [Fintype V]
    {L : (J → V) → ℝ} {c : ℝ} {b r : ℕ}

theorem bound_halves (A : Finset J)
    (h : Bound (bend (fun a => a ∈ A) L) c)
    (F : (↥A → V) → ℝ) (G : (↥(Aᶜ) → V) → ℝ) :
    |∑ x : J → V, L x * (F (fun a => x a.val) * G (fun a => x a.val))| ≤
      c * (size F * size G) := by
  let e : ({a // a ∉ A} → V) ≃ (↥(Aᶜ) → V) :=
    (Equiv.subtypeEquivRight fun a => (mem_compl (s := A) (a := a)).symm).arrowCongr (Equiv.refl V)
  have h₁ := h.2 F (fun v => G (e v))
  rw [size_equiv,mul_assoc] at h₁
  refine le_trans (le_of_eq (congrArg abs ?_)) h₁
  rw [← Fintype.sum_prod_type',← (Equiv.piEquivPiSubtypeProd (fun a => a ∈ A) (fun _ => V)).symm.sum_comp]
  refine sum_congr rfl fun y _ => ?_
  let j := (Equiv.piEquivPiSubtypeProd (fun a => a ∈ A) (fun _ => V)).symm y
  have hx₁ : (fun a : ↥A => j a.val) = y.1 := by
    funext a
    exact dite_eq_left a.property
  have hx₂ : (fun a : ↥(Aᶜ) => j a.val) = e y.2 := by
    funext a
    exact dite_eq_right (mem_compl.mp a.property)
  rw [mul_assoc]
  exact congrArg (L j * ·) (congrArg₂ (· * ·) (congrArg F hx₁) (congrArg G hx₂))

variable {U : (Fin b → V) → ℝ} {i : Fin b} {A : Finset (Fin b)}

theorem direction_bend (h : Contract.Direction r U) (ha : A ∈ others i) :
    Bound (bend (fun a => a ∈ insert i A) U) ((r:ℝ)^(-150:ℝ)) := by
  obtain ⟨h₁,h₂,h₃,_⟩ := other_card ha
  rw [Fintype.card_fin] at h₂
  obtain ⟨a,hop⟩ := h.small (by omega)
  have hx := card_pos.mp h₁
  obtain ⟨j,hj⟩ := card_pos.mp h₃
  have ht (j : Fin b) : Bound (Tensor.slot j U) ((r:ℝ)^(-150:ℝ)) :=
    ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _,hop.of_symmetric h.symmetric j⟩
  have hb : Fintype.card (Fin b) ≤ 3 := by simpa using h.high
  convert partition_cross isCross_bound (fun h => Bound.transpose h)
    ht hb (fun a => a ∈ insert i A) hx ⟨j,mem_compl.mp hj⟩ using 1


variable {E H : (Ω → ℝ) → ℝ} {Q : V → Ω → ℝ} {u : V → ℝ}

theorem proper_bound (hr : 3 ≤ r) (hH : LinearOn H Q) (hone : H (fun _ => 1) = 1)
    (hU : Contract.Direction r U)
    (h : ∀ k : ℕ, 1 ≤ k → k < b → size (delta (J := Fin k) E H Q u) ≤ r)
    (ha : A ∈ others i) :
    |∑ x : Fin b → V, U x *
      (delta E H Q u (fun a : ↥(insert i A) => x a.val) *
       read E H Q u (fun a : ↥(insert i A)ᶜ => x a.val))| ≤ (r:ℝ)^(-143:ℝ) := by
  have hh := other_cost ha hH hone hr (by simpa using hU.high)
    (fun k hk hk' => h k hk (by simpa using hk'))
  refine (bound_halves _ (direction_bend hU ha) _ _).trans
    ((mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (r:ℝ)^(-150:ℝ))).trans_eq ?_)
  rw [← Real.rpow_natCast,← Real.rpow_add (by positivity)]
  norm_num

theorem others_count (hr : 3 ≤ r) (hb : b ≤ 3) (i : Fin b) :
    (#(others i):ℝ) * (r:ℝ)^(-143:ℝ) ≤ (r:ℝ)^(-140:ℝ) := by
  have h₁ : #(others i) ≤ 2^3 := by
    unfold others
    refine card_erase_le.trans ?_
    rw [card_powerset]
    refine Nat.pow_le_pow_right (by decide) ?_
    exact (card_le_univ _).trans (by simpa using hb)
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have h₂ : (#(others i):ℝ) ≤ (r:ℝ)^3 :=
    (Nat.cast_le.mpr h₁).trans ((by norm_num : ((2^3:ℕ):ℝ) ≤ (3:ℝ)^3).trans
      (pow_le_pow_left₀ (by norm_num) hr' _))
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (r:ℝ)^(-143:ℝ))).trans_eq ?_
  rw [← Real.rpow_natCast,← Real.rpow_add (by positivity)]
  norm_num

theorem read_direction (hr : 3 ≤ r) (hH : LinearOn H Q) (hone : H (fun _ => 1) = 1)
    (hU : Contract.Direction r U)
    (h : ∀ k : ℕ, 1 ≤ k → k < b → size (delta (J := Fin k) E H Q u) ≤ r) :
    |∑ x, U x * delta E H Q u x| ≤ |∑ x, U x * read E H Q u x| + (r:ℝ)^(-140:ℝ) := by
  let i : Fin b := ⟨0,hU.low⟩
  let g (A : Finset (Fin b)) (x : Fin b → V) :=
    U x * (delta E H Q u (fun a : ↥(insert i A) => x a.val) *
       read E H Q u (fun a : ↥(insert i A)ᶜ => x a.val))
  have he : (∑ x, U x * delta E H Q u x) =
      (∑ x, U x * read E H Q u x) - ∑ A ∈ others i, ∑ x, g A x := by
    rw [eq_sub_iff_add_eq,sum_comm (s := others i),← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    unfold g
    rw [← mul_sum,← mul_add,← split hH hone i x]
  rw [he]
  refine (abs_sub _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans ?_))
  refine (sum_le_sum fun _ ha => proper_bound hr hH hone hU h ha).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact others_count hr hU.high i


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction
end

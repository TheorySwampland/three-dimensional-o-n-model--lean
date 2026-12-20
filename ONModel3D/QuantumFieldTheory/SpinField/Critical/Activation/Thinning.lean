module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Deletion
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Independent retention of a random subset in os/vector/activate.md
(3)–(5). All identities are finite polynomials, including at 0 and 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation


variable {α : Type} [DecidableEq α] {A S : Finset α} {x : α}

variable {θ : ℝ}

omit [DecidableEq α] in
def thin (S : Finset α) (θ : ℝ) (F : Finset α → ℝ) : ℝ :=
  ∑ U ∈ S.powerset, θ^U.card * (1-θ)^(S.card-U.card) * F U

omit [DecidableEq α] in
theorem thin_empty (θ : ℝ) (F : Finset α → ℝ) : thin ∅ θ F = F ∅ := by
  simp [thin]

theorem thin_insert (hx : x ∉ S) (θ : ℝ) (F : Finset α → ℝ) :
    thin (insert x S) θ F =
      (1-θ) * thin S θ F + θ * thin S θ (fun U => F (insert x U)) := by
  unfold thin
  rw [Charge.Multi.sum_insert_powerset hx,Finset.card_insert_of_notMem hx,
    Finset.mul_sum,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro U hU
    have hc := Finset.card_le_card (Finset.mem_powerset.mp hU)
    rw [show S.card+1-U.card = S.card-U.card+1 by omega,pow_succ]
    ring
  · apply Finset.sum_congr rfl
    intro U hU
    have hn : x ∉ U := fun h => hx (Finset.mem_powerset.mp hU h)
    rw [Finset.card_insert_of_notMem hn,Nat.add_sub_add_right,pow_succ]
    ring

theorem thin_zero (S : Finset α) (F : Finset α → ℝ) : thin S 0 F = F ∅ := by
  induction S using Finset.induction_on with
  | empty => exact thin_empty _ _
  | @insert x S hx ih => simp [thin_insert hx,ih]

theorem thin_one (S : Finset α) (F : Finset α → ℝ) : thin S 1 F = F S := by
  induction S using Finset.induction_on generalizing F with
  | empty => exact thin_empty _ _
  | @insert x S hx ih => simp [thin_insert hx,ih]

theorem thin_const (S : Finset α) (θ c : ℝ) : thin S θ (fun _ => c) = c := by
  induction S using Finset.induction_on with
  | empty => exact thin_empty _ _
  | @insert x S hx ih => rw [thin_insert hx,ih]; ring

omit [DecidableEq α] in
theorem thin_mono (hθ : θ ∈ Set.Icc (0:ℝ) 1) {F G : Finset α → ℝ}
    (hle : ∀ U ⊆ S, F U ≤ G U) : thin S θ F ≤ thin S θ G :=
  Finset.sum_le_sum fun U hU => mul_le_mul_of_nonneg_left
    (hle U (Finset.mem_powerset.mp hU))
    (mul_nonneg (pow_nonneg hθ.1 _) (pow_nonneg (sub_nonneg.mpr hθ.2) _))

omit [DecidableEq α] in
theorem thin_nonneg (hθ : θ ∈ Set.Icc (0:ℝ) 1) {F : Finset α → ℝ}
    (hle : ∀ U ⊆ S, 0 ≤ F U) : 0 ≤ thin S θ F :=
  Finset.sum_nonneg fun U hU => mul_nonneg
    (mul_nonneg (pow_nonneg hθ.1 _) (pow_nonneg (sub_nonneg.mpr hθ.2) _))
    (hle U (Finset.mem_powerset.mp hU))

omit [DecidableEq α] in
theorem thin_sum {ι : Type} (S : Finset α) (θ : ℝ) (D : Finset ι)
    (F : ι → Finset α → ℝ) :
    thin S θ (fun U => ∑ i ∈ D, F i U) = ∑ i ∈ D, thin S θ (F i) := by
  simp only [thin,Finset.mul_sum]
  rw [Finset.sum_comm]

omit [DecidableEq α] in
theorem thin_sub (S : Finset α) (θ : ℝ) (F G : Finset α → ℝ) :
    thin S θ (fun U => F U - G U) = thin S θ F - thin S θ G := by
  simp only [thin,mul_sub,Finset.sum_sub_distrib]

theorem thin_marked (S : Finset α) (θ : ℝ) (G : α → Finset α → ℝ) :
    thin S θ (fun U => ∑ x ∈ U, G x (U.erase x)) =
      θ * ∑ x ∈ S, thin (S.erase x) θ (G x) := by
  simp only [thin,Finset.mul_sum]
  rw [sum_marked]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro U hu
  have hn := notMem_of_subset_erase (Finset.mem_powerset.mp hu)
  rw [Finset.erase_insert hn,Finset.card_insert_of_notMem hn,
    Finset.card_erase_of_mem hx,show S.card - (U.card+1) = S.card - 1 - U.card by omega,
    pow_succ]
  ring

theorem thin_deriv (S : Finset α) (θ : ℝ) (F : Finset α → ℝ) :
    HasDerivAt (fun t => thin S t F)
      (∑ x ∈ S, thin (S.erase x) θ (fun U => F (insert x U) - F U)) θ := by
  induction S using Finset.induction_on generalizing F with
  | empty => simpa only [thin_empty,Finset.sum_empty] using hasDerivAt_const θ (F ∅)
  | @insert x S hx ih =>
    simp only [thin_insert hx]
    have hd := (((hasDerivAt_id' θ).const_sub 1).fun_mul (ih F)).fun_add
      ((hasDerivAt_id' θ).fun_mul (ih (fun U => F (insert x U))))
    convert hd using 1
    rw [Finset.sum_insert hx,Finset.erase_insert hx,thin_sub]
    have he (a : α) (ha : a ∈ S) :
        thin ((insert x S).erase a) θ (fun U => F (insert a U) - F U) =
          (1-θ) * thin (S.erase a) θ (fun U => F (insert a U) - F U) +
          θ * thin (S.erase a) θ (fun U => F (insert x (insert a U)) - F (insert x U)) := by
      rw [Finset.erase_insert_of_ne (show x ≠ a by rintro rfl; exact hx ha),
        thin_insert (show x ∉ S.erase a from fun h => hx (Finset.mem_erase.mp h).2)]
      simp only [Finset.insert_comm a x]
    rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end

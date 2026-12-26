module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Gaussian.Integration

/-! The product moments with an arbitrary negative on-site quadratic potential are
matchings for the inverse of the corrected precision. The exchange and the scalar
reference integral agree with Stiffness.Predict.expect_tilted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Gaussian

open Stiffness Large.Wick Finset
open Stiffness.Predict (tensor)

variable {V κ ι : Type*} [Fintype V] [Fintype κ] [DecidableEq V] [DecidableEq κ] [DecidableEq ι]
  {J : V → V → ℝ} {d : V → ℝ} {G : V × κ → V × κ → ℝ} {B : V → Matrix κ κ ℝ}

theorem expect_tilted (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
    (hd : ∀ y, rate J y < d y) (hB : ∀ x, (B x).PosSemidef)
    (hG : ∀ u w : V × κ → ℝ, (∀ x k, d x * u (x,k) + (∑ l, B x k l * u (x,l)) -
      ∑ y, J x y * u (y,k) = w (x,k)) → ∀ x, u x = ∑ y, G x y * w y)
    (c : ι → V × κ → ℝ) (l : V × κ → ℝ)
    (hC : ∀ s t, gram G (c s) (c t) = gram G (c t) (c s)) (T : Finset ι) :
    expect (tensor κ J) (fun p => d p.1) (tilted B c l T) =
      matching (fun s => gram G (c s) l) (fun s t => gram G (c s) (c t)) T *
      expect (tensor κ J) (fun p => d p.1) (tilted B c l ∅) := by
  let E := expect (tensor κ J) (fun p => d p.1)
  have hc := tensor_symm (κ := κ) hJ
  have hn := tensor_nonneg (κ := κ) hJ0
  have hd' := tensor_rate (κ := κ) hd
  have hstep {s : ι} {T : Finset ι} (hs : s ∉ T) : E (tilted B c l (insert s T)) =
      gram G (c s) l * E (tilted B c l T) +
        ∑ t ∈ T, gram G (c s) (c t) * E (tilted B c l (T.erase t)) := by
    have e₁ : tilted B c l (insert s T) = fun ξ => linear (c s) ξ * tilted B c l T ξ := by
      funext ξ
      simp only [tilted, Predict.tilted, prod_insert hs, mul_assoc]
    have ht (i : V × κ) (t : ι) : Tame (fun _ => 0) fun ξ => c t i * tilted B c l (T.erase t) ξ :=
      (tame_tilted hB c l _).const_mul _
    have ht' (i : V × κ) : Tame (fun _ => 0) fun ξ => l i * tilted B c l T ξ :=
      (tame_tilted hB c l _).const_mul _
    have h₁ := Gaussian.expect_linear_mul hJ hJ0 hd hG (tame_tilted hB c l T)
      (fun i => (Tame.sum (fun _ => le_rfl) _ fun t _ => ht i t).add (ht' i))
      (hasDerivAt_tilted hB c l T) (c s)
    have e₂ (z : V × κ) :
        E (fun ξ => ∑ t ∈ T, c t z * tilted B c l (T.erase t) ξ + l z * tilted B c l T ξ) =
          ∑ t ∈ T, c t z * E (tilted B c l (T.erase t)) + l z * E (tilted B c l T) := by
      unfold E
      rw [expect_add hc hn hd' (Tame.sum (fun _ => le_rfl) _ fun t _ => ht z t) (ht' z),
        expect_sum hc hn hd' _ fun t _ => ht z t]
      simp only [expect_const_mul]
    rw [e₁]
    refine h₁.trans ?_
    dsimp only [E] at e₂ ⊢
    simp only [e₂, mul_add, sum_add_distrib]
    rw [add_comm]
    congr 1
    · rw [gram, sum_mul]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    · simp only [mul_sum]
      rw [sum_congr rfl fun y _ => sum_comm, sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [gram, sum_mul]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  change E _ = _ * E _
  induction hcard : T.card using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    subst hcard
    rcases T.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · rw [matching_empty, one_mul]
    · have hlt := card_erase_lt_of_mem hs
      have h₁ := hstep (notMem_erase s T)
      rw [insert_erase hs, ih _ hlt _ rfl] at h₁
      rw [h₁, matching_eq hC hs, add_mul, mul_assoc, sum_mul]
      congr 1
      refine sum_congr rfl fun t _ => ?_
      rw [ih _ (card_erase_le.trans_lt hlt) _ rfl, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Gaussian
end

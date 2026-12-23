module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Speed.Algebra
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity

/-! Pass to shells of very different sizes. A smaller shell seen from either side of a mark agrees with the same shell seen from the marked site, while the return from a larger shell to a much smaller one costs nothing. Averages over sparse lists of shells remove the diagonal, and the two bounds at a mark determine both limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Speed

open Filter Finset
open scoped Topology

/-- Readings of one window at one site on a list of shells: the mean near an endpoint,
the mean on one side of a mark, both sides of a mark, and two shells on one side. -/
structure Shells (J : ℝ) (c n : ℕ → ℝ) (s r : ℕ → ℕ → ℝ) (C : ℝ) : Prop where
  positive : 0 < J
  bounded : ∀ k, 0 ≤ c k ∧ c k ≤ C ∧ 0 ≤ n k ∧ n k ≤ C
  both : ∀ k l, 0 ≤ s k l
  side : ∀ k l, 0 ≤ r k l
  comm : ∀ k l, s k l = s l k
  diagonal : ∀ k, r k k ≤ C
  form : ∀ (T : Finset ℕ) (t : ℕ → ℝ), (∀ k, 0 ≤ t k) →
    (∑ k ∈ T, t k * c k)^2*J - 2*(∑ k ∈ T, t k * c k)*(∑ k ∈ T, t k * n k) +
      ∑ k ∈ T, ∑ l ∈ T, t k * t l * s k l ≤ 0
  time : ∀ (T : Finset ℕ) (t : ℕ → ℝ), (∀ k, 0 ≤ t k) → ∀ a : ℝ,
    0 ≤ a^2*J - 4*a*(∑ k ∈ T, t k * n k) +
      2*∑ k ∈ T, ∑ l ∈ T, t k * t l * (s k l + r k l + r l k)

variable {J C : ℝ} {c n : ℕ → ℝ} {s r : ℕ → ℕ → ℝ} {V : Ultrafilter ℕ}

/-- The two iterated comparisons, the smaller shell being sent to zero first. -/
structure Nested (V : Ultrafilter ℕ) (s r : ℕ → ℕ → ℝ) (σ : ℝ) : Prop where
  limit : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in V, ∀ᶠ k in V, |s k l - σ| ≤ ε
  same : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in V, ∀ᶠ k in V, r k l ≤ s k l + ε
  back : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in V, ∀ᶠ k in V, r l k ≤ ε

theorem sparse {P : ℕ → Prop} {Q : ℕ → ℕ → Prop} (hP : ∀ᶠ l in V, P l)
    (hQ : ∀ᶠ l in V, ∀ᶠ k in V, Q l k) :
    ∃ f : ℕ → ℕ, (∀ i, P (f i)) ∧ ∀ i j, i < j → Q (f i) (f j) := by
  obtain ⟨f,hf,hg⟩ := exists_seq_of_forall_finset_exists
    (fun l => P l ∧ ∀ᶠ k in V, Q l k) Q (fun T hT => by
      have h := (eventually_all_finset T).mpr fun x hx => (hT x hx).2
      exact ((hP.and hQ).and h).exists.imp fun _ hy => ⟨hy.1,hy.2⟩)
  exact ⟨f,fun i => (hf i).1,fun i j h => hg i j h⟩

theorem pair_sum {f : ℕ → ℕ} (hf : Function.Injective f) (M : ℕ) (F : ℕ → ℝ) :
    ∑ k ∈ (range M).image f, F k = ∑ i ∈ range M, F (f i) :=
  sum_image fun _ _ _ _ h => hf h

/-- Upper bound for a double sum from one bound on the diagonal and one off it. -/
theorem square_le {G : ℕ → ℕ → ℝ} {D K : ℝ} (M : ℕ) (hd : ∀ i, G i i ≤ D)
    (ho : ∀ i j, i ≠ j → G i j ≤ K) (hK : 0 ≤ K) :
    ∑ i ∈ range M, ∑ j ∈ range M, G i j ≤ M*D + M^2*K := by
  have hh (i : ℕ) (hi : i ∈ range M) : ∑ j ∈ range M, G i j ≤ D + M*K := by
    rw [← add_sum_erase _ _ hi]
    refine add_le_add (hd i) ((sum_le_sum fun j hj => ho i j (ne_of_mem_erase hj).symm).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hK
    exact_mod_cast (card_erase_le.trans_eq (card_range M))
  refine (sum_le_sum hh).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

theorem le_square {G : ℕ → ℕ → ℝ} {K : ℝ} (M : ℕ) (hd : ∀ i, 0 ≤ G i i)
    (ho : ∀ i j, i ≠ j → K ≤ G i j) :
    (M^2-M)*K ≤ ∑ i ∈ range M, ∑ j ∈ range M, G i j := by
  have hh (i : ℕ) (hi : i ∈ range M) : (M-1:ℝ)*K ≤ ∑ j ∈ range M, G i j := by
    rw [← add_sum_erase _ _ hi]
    refine le_trans ?_ (le_add_of_nonneg_left (hd i))
    refine le_trans ?_ (sum_le_sum fun j hj => ho i j (ne_of_mem_erase hj).symm)
    rw [sum_const,card_erase_of_mem hi,card_range,nsmul_eq_mul,Nat.cast_pred (Nat.pos_of_ne_zero
      (by rintro rfl; simp at hi))]
  refine le_trans (le_of_eq ?_) (sum_le_sum hh)
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Speed
end

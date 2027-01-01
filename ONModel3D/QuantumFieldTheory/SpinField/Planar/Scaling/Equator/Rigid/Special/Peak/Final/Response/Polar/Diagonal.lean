module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Polar.Sieve
import Mathlib.Tactic.Positivity

/-! The positive diagonal determines the mixed derivative. A simple
power-of-two bound suffices for each fixed order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Set Filter Real Finset Equiv
open scoped Topology ContDiff

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : E → ℝ} {x : E}

open scoped Classical

variable (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ)
    (v : Fin n → E)


def all (n : ℕ) := (univ : Finset (Fin n → Fin n)).filter Function.Surjective

theorem diagonal (hs : ∀ σ : Perm (Fin n), T (v ∘ σ) = T v) :
    (∑ s ∈ (univ : Finset (Fin n)).powerset,
      (-1:ℝ)^s.card * T (fun _ => ∑ j, drop v s j)) = ((all n).card:ℝ) * T v := by
  have hh (s : Finset (Fin n)) :
      T (fun _ => ∑ j, drop v s j) = ∑ r : Fin n → Fin n, T (drop v s ∘ r) :=
    T.map_sum (α := fun _ => Fin n) (fun _ => drop v s)
  simp_rw [hh,mul_sum]
  rw [sum_comm]
  simp_rw [sieve]
  rw [← sum_filter,all,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun r hr => ?_
  exact hs (Equiv.ofBijective r (Finite.surjective_iff_bijective.mp (mem_filter.mp hr).2))

theorem price (hs : ∀ σ : Perm (Fin n), T (v ∘ σ) = T v)
    {C : ℝ} (h : ∀ s : Finset (Fin n), |T (fun _ => ∑ j ∈ s, v j)| ≤ C) :
    |T v| ≤ 2^n * C := by
  have hn : 1 ≤ ((all n).card:ℝ) := by
    exact_mod_cast card_pos.mpr (show (all n).Nonempty from
      ⟨id,mem_filter.mpr ⟨mem_univ _,Function.surjective_id⟩⟩)
  refine (le_mul_of_one_le_left (abs_nonneg (T v)) hn).trans ?_
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (all n).card),← abs_mul,← diagonal T v hs]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hc (s : Finset (Fin n)) (_ : s ∈ (univ : Finset (Fin n)).powerset) :
      |(-1:ℝ)^s.card * T (fun _ => ∑ j, drop v s j)| ≤ C := by
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    have hd : ∑ j, drop v s j = ∑ j ∈ univ.filter (fun j => j ∉ s), v j := by
      simp [sum_filter,drop]
    rw [hd]
    exact h _
  exact (sum_le_card_nsmul _ _ _ hc).trans_eq (by
    rw [nsmul_eq_mul,card_powerset,card_univ,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat])

end Polar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end

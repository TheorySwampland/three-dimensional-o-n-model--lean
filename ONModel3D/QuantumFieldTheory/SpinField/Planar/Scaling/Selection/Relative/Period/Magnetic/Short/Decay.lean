module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Wave
import Mathlib.Tactic.Linarith

/-! Contracting scalar dynamics remain bounded after a nilpotent
matrix perturbation. Work coordinatewise in each successive power
of the nilpotent ideal, without choosing a norm on the algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short

open Module Finset Filter
open Letter.Period.Magnetic.Germ (WeakBound)

variable {R I : Type} [CommRing R] [Algebra ℝ R] {ρ : ℝ}

theorem weak_eventually {x : ℕ → R} (h : ∀ L : Dual ℝ R,
    ∃ C, ∀ᶠ n in atTop, |L (x n)| ≤ C) : WeakBound x := by
  intro L
  obtain ⟨C,hC⟩ := h L
  obtain ⟨N,hN⟩ := eventually_atTop.1 hC
  refine ⟨max C (∑ k ∈ range N, |L (x k)|),fun n => ?_⟩
  rcases le_or_gt N n with hn|hn
  · exact le_max_of_le_left (hN _ hn)
  exact le_max_of_le_right (single_le_sum (f := fun k => |L (x k)|)
    (fun k _ => abs_nonneg _) (mem_range.mpr hn))

theorem weak_sum {s : Finset I} {x : I → ℕ → R} (h : ∀ i ∈ s, WeakBound (x i)) :
    WeakBound (fun n => ∑ i ∈ s, x i n) := by
  intro L
  choose! C hC using fun i hi => h i hi L
  refine ⟨∑ i ∈ s, C i,fun n => ?_⟩
  rw [map_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => hC i hi n)

private theorem scalar_bound (hρ : 0 ≤ ρ) (hu : ρ < 1) {C : ℝ} {x : ℕ → ℝ}
    (h : ∀ n, |x (n+1)| ≤ ρ * (|x n| + C)) : ∃ D, ∀ n, |x n| ≤ D := by
  let D := max |x 0| (ρ*C/(1-ρ))
  have he : ρ*C ≤ D*(1-ρ) := (div_le_iff₀ (sub_pos.mpr hu)).mp (le_max_right _ _)
  have hd : ρ*(D+C) ≤ D := by linarith only [he]
  refine ⟨D,fun n => ?_⟩
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    exact (h n).trans ((mul_le_mul_of_nonneg_left (add_le_add ih le_rfl) hρ).trans hd)

variable [Fintype I]

theorem perturbed {J : Ideal R} {M : ℕ} (hJ : J^M = ⊥)
    {D : I → I → R} (hD : ∀ i j, D i j ∈ J) (hρ : 0 ≤ ρ) (hu : ρ < 1)
    {x : ℕ → I → R} (hx : ∀ n i, x (n+1) i = ρ • (x n i + ∑ j, D i j * x n j))
    (i : I) : WeakBound (fun n => x n i) := by
  have hh (k : ℕ) : ∀ c ∈ J^(M-k), ∀ i, WeakBound (fun n => c*x n i) := by
    induction k with
    | zero =>
      intro c hc j L
      rw [Nat.sub_zero,hJ,Ideal.mem_bot] at hc
      exact ⟨0,fun n => by simp [hc]⟩
    | succ k ih =>
      intro c hc i L
      by_cases hk : M ≤ k
      · exact ih c (by rw [Nat.sub_eq_zero_of_le hk,pow_zero,Ideal.one_eq_top]
                       exact Submodule.mem_top) i L
      have hd (j : I) : c * D i j ∈ J^(M-k) := by
        rw [show M-k = M-(k+1)+1 by omega,pow_succ]
        exact Ideal.mul_mem_mul hc (hD i j)
      choose C hC using fun j => ih _ (hd j) j L
      refine scalar_bound hρ hu (C := ∑ j, C j) (x := fun n => L (c*x n i)) fun n => ?_
      rw [hx,mul_smul_comm,mul_add,mul_sum,map_smul,smul_eq_mul,map_add,map_sum,
        abs_mul,abs_of_nonneg hρ]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) hρ
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [← mul_assoc]
      exact hC j n
  have hn : (1:R) ∈ J^(M-M) := by rw [Nat.sub_self,pow_zero,Ideal.one_eq_top]; exact Submodule.mem_top
  simpa only [one_mul] using hh M 1 hn i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short
end

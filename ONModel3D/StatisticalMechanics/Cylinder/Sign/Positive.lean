module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Equation
import Mathlib.Tactic

/-! Uniform positivity in the presence of a strictly positive external field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

open FixedCenter.Large.Sign (Positive energy spread spread_mono spread_add)

variable [Fintype I] [DecidableEq I] {A : I → I → ℝ} {c : I → ℝ}

theorem one_le_mass (hA : ∀ i j, 0 ≤ A i j) (hc : ∀ i, 0 ≤ c i) (x : I → ℝ) :
    1 ≤ mass A c x := by
  let J := ghost A c
  let r := extend x
  have he : 0 ≤ spread (energy J) r := by
    simpa only [mul_one] using
      (Positive.energy_mul (x := r) (ghost_nonneg hA hc) Positive.one).nonneg
  have h : spread (fun _ => 1) r = 1 := by
    simp [spread]
  rw [mass, FixedCenter.Large.Sign.partition_eq, FixedCenter.Large.Sign.mass]
  refine le_trans (b := spread (fun y => energy J y + 1) r) ?_
    (spread_mono fun _ => Real.add_one_le_exp _)
  rw [spread_add, h]
  exact le_add_of_nonneg_left he

theorem first_lower (hs : ∀ i j, A i j = A j i) (hA : ∀ i j, 0 ≤ A i j)
    (hc : ∀ i, 0 ≤ c i) (i : I) (x : I → ℝ) :
    c i * x i ^ 2 ≤ first A c i x := by
  let f := fun y => c i * mass A c y + ∑ k, A i k * first A c k y
  have hf : Continuous f := (continuous_const.mul continuous_mass).add
    (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_first k))
  have h (y) : 0 ≤ f y - c i := by
    have : 0 ≤ ∑ k, A i k * first A c k y :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hA i k) (first_nonneg hs hA hc k y)
    exact sub_nonneg.mpr ((le_mul_of_one_le_right (hc i) (one_le_mass hA hc y)).trans
      (le_add_of_nonneg_right this))
  have he := Wick.sweep_nonneg i h x
  have eq : Wick.sweep i f x = Wick.sweep i (fun y => f y - c i) x + x i * (x i * c i) := by
    have hu := congrFun (Wick.sweep_add i (hf.sub (continuous_const (y := c i)))
      (continuous_const (y := c i))) x
    simpa [Wick.sweep] using hu
  rw [first_eq hs]
  change _ ≤ Wick.sweep i f x
  rw [eq]
  linarith

theorem first_ge (hs : ∀ i j, A i j = A j i) (hA : ∀ i j, 0 ≤ A i j)
    (hc : ∀ i, 0 < c i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i (x : I → ℝ), (∀ k, |x k| ≤ 1) → δ * (x i)^2 ≤ first A c i x := by
  rcases isEmpty_or_nonempty I with h | h
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
  exact ⟨c j, hc j, fun i x _ =>
    (mul_le_mul_of_nonneg_right (hj i (Finset.mem_univ _)) (sq_nonneg _)).trans
      (first_lower hs hA (fun i => (hc i).le) i x)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end

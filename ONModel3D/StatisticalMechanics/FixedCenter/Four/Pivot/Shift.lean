module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot.Regular

/-! Moving a single spin coordinate. The two preferred axes
leave the weight unchanged. Outside that plane the variation is an
explicit negative quadratic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot

open Finset MeasureTheory Moderate
open Moderate.Coupling (Distinct)
open scoped InnerProductSpace

variable {T : Type} [Fintype T] [AddCommGroup T] [DecidableEq T] {N : ℕ+}
  {β s h : ℝ} {p : Site →+ T} {a b c d : Fin N}

open Function (update)

omit [AddCommGroup T] in
theorem penalty_change (a b : Fin N) (s : ℝ) (y : Vertex T → SpinSpace N)
    (i : Vertex T) (z : SpinSpace N) :
    penalty a b s (update y i z) =
      penalty a b s y + load s i * (outside a b z - outside a b (y i)) := by
  rw [add_comm, ← sub_eq_iff_eq_add, penalty, penalty, ← sum_sub_distrib, sum_eq_single i]
  · rw [Function.update_self, mul_sub]
  · intro j _ hj
    rw [Function.update_of_ne hj, sub_self]
  · simp

theorem g_change (β : ℝ) (p : Site →+ T) (a b : Fin N) (s h : ℝ)
    (y : Vertex T → SpinSpace N) (i : Vertex T) (z : SpinSpace N) :
    g β p a b s h (update y i z) =
      g β p a b s h y * Real.exp (-(load s i * (outside a b z - outside a b (y i)))) := by
  simp only [g, weight_eq, penalty_change, neg_add, Real.exp_add, mul_assoc]

theorem g_step (β : ℝ) (p : Site →+ T) (a b : Fin N) (s h : ℝ) (hd : d = a ∨ d = b)
    (y : Vertex T → SpinSpace N) (i : Vertex T) (t : ℝ) :
    g β p a b s h (update y i (y i + t • EuclideanSpace.single d 1)) = g β p a b s h y := by
  have he : outside a b (y i + t • EuclideanSpace.single d 1) = outside a b (y i) := by
    refine outside_congr fun k ha hb => ?_
    rcases hd with rfl | rfl
    · simp [ha]
    · simp [hb]
  rw [g_change, he, sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one]

theorem g_flat (β : ℝ) (p : Site →+ T) (a b : Fin N) (s h : ℝ) :
    Pair.Flat b (g β p a b s h) :=
  Pair.flat_of_eq fun i y t => g_step β p a b s h (.inr rfl) y i t

omit [Fintype T] [AddCommGroup T] in
theorem coord_step (hdc : d ≠ c) (y : Vertex T → SpinSpace N) (i j : Vertex T) (t : ℝ) :
    (update y i (y i + t • EuclideanSpace.single d 1) j) c = y j c := by
  by_cases hi : j = i
  · subst j
    simp [hdc.symm]
  · rw [Function.update_of_ne hi]

theorem f_change (β : ℝ) (p : Site →+ T) (a b : Fin N) (s h : ℝ) (hdc : d ≠ c)
    (S : Finset T) (ξ : S → ℝ) (y : Vertex T → SpinSpace N) (i : Vertex T) (t : ℝ) :
    f β p a b s h c S ξ (update y i (y i + t • EuclideanSpace.single d 1)) =
      g β p a b s h (update y i (y i + t • EuclideanSpace.single d 1)) *
        Noise.phi S (fun k => y (.inr k) c) ξ := by
  simp only [f, coord_step hdc]

theorem f_flat (β : ℝ) (p : Site →+ T) (a : Fin N) (s h : ℝ) (hbc : b ≠ c)
    (S : Finset T) (ξ : S → ℝ) : Pair.Flat b (f β p a b s h c S ξ) := by
  apply Pair.flat_of_eq
  intro i y t
  rw [f_change β p a b s h hbc, g_step β p a b s h (.inr rfl)]
  rfl

theorem f_flat_first (β : ℝ) (p : Site →+ T) (b : Fin N) (s h : ℝ) (hac : a ≠ c)
    (S : Finset T) (ξ : S → ℝ) : Pair.Flat a (f β p a b s h c S ξ) := by
  apply Pair.flat_of_eq
  intro i y t
  rw [f_change β p a b s h hac, g_step β p a b s h (.inl rfl)]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot
end

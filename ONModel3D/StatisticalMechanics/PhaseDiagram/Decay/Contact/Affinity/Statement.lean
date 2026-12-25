module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Data.PNat.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Path sums over distinct slots, plateau/affinity.md (5). The comparison of two fields
is proved in `Affinity.Result`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity



variable {ι : Type} [DecidableEq ι]

/-- The sum over the paths of distinct slots which start at `k`, continue in `T` and end
with the weight `u`. The slots left over are read by `φ`. -/
def route (C : ι → ι → ℝ) (u : ι → ℝ) (φ : Finset ι → ℝ) (k : ι) (T : Finset ι) : ℝ :=
  u k * φ T + ∑ j ∈ T.attach, C k j * route C u φ j (T.erase j)
termination_by T.card
decreasing_by exact Finset.card_erase_lt_of_mem j.property

theorem route_eq (C : ι → ι → ℝ) (u : ι → ℝ) (φ : Finset ι → ℝ) (k : ι) (T : Finset ι) :
    route C u φ k T = u k * φ T + ∑ j ∈ T, C k j * route C u φ j (T.erase j) := by
  rw [route, Finset.sum_attach T fun j => C k j * route C u φ j (T.erase j)]

/-- The sum over the directed paths of distinct slots in `T`. -/
def paths (C : ι → ι → ℝ) (u : ι → ℝ) (φ : Finset ι → ℝ) (T : Finset ι) : ℝ :=
  ∑ k ∈ T, u k * route C u φ k (T.erase k)

section

variable {C : ι → ι → ℝ} {u : ι → ℝ} {φ ψ : Finset ι → ℝ}

theorem route_mono (hC : ∀ j k, 0 ≤ C j k) (hu : ∀ k, 0 ≤ u k) (h : ∀ T, φ T ≤ ψ T) :
    ∀ (n : ℕ) (T : Finset ι), T.card = n → ∀ k, route C u φ k T ≤ route C u ψ k T := by
  intro n
  induction n with
  | zero =>
    intro T hT k
    obtain rfl := Finset.card_eq_zero.mp hT
    simp only [route_eq _ _ _ _ ∅, Finset.sum_empty, add_zero]
    exact mul_le_mul_of_nonneg_left (h _) (hu k)
  | succ n ih =>
    intro T hT k
    rw [route_eq _ _ φ, route_eq _ _ ψ]
    refine add_le_add (mul_le_mul_of_nonneg_left (h _) (hu k)) (Finset.sum_le_sum fun j hj => ?_)
    exact mul_le_mul_of_nonneg_left
      (ih _ (by rw [Finset.card_erase_of_mem hj, hT, Nat.add_sub_cancel]) j) (hC k j)

theorem paths_mono (hC : ∀ j k, 0 ≤ C j k) (hu : ∀ k, 0 ≤ u k) (h : ∀ T, φ T ≤ ψ T)
    (T : Finset ι) : paths C u φ T ≤ paths C u ψ T :=
  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (route_mono hC hu h _ _ rfl k) (hu k)

theorem route_add (n : ℕ) : ∀ (T : Finset ι), T.card = n → ∀ k (x y : ℝ),
    route C u (fun S => x * φ S + y * ψ S) k T =
      x * route C u φ k T + y * route C u ψ k T := by
  induction n with
  | zero =>
    intro T hT k x y
    obtain rfl := Finset.card_eq_zero.mp hT
    simp only [route_eq _ _ _ _ ∅, Finset.sum_empty, add_zero]
    ring
  | succ n ih =>
    intro T hT k x y
    rw [route_eq, route_eq _ _ φ, route_eq _ _ ψ, Finset.sum_congr rfl fun j hj => by
      rw [ih _ (by rw [Finset.card_erase_of_mem hj, hT, Nat.add_sub_cancel]) j x y]]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have h1 : ∀ j, C k j * (x * route C u φ j (T.erase j)) =
      x * (C k j * route C u φ j (T.erase j)) := fun j => by ring
    have h2 : ∀ j, C k j * (y * route C u ψ j (T.erase j)) =
      y * (C k j * route C u ψ j (T.erase j)) := fun j => by ring
    simp only [h1, h2]
    ring

theorem paths_add (T : Finset ι) (x y : ℝ) :
    paths C u (fun S => x * φ S + y * ψ S) T = x * paths C u φ T + y * paths C u ψ T := by
  simp only [paths, route_add _ _ rfl, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

end

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity
end

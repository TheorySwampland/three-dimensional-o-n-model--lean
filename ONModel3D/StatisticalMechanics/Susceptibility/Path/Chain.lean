module

public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Transport

/-! Walk kernels for walks with a positive vertex degree at each step.
This grading makes the first-step equation unique without a smallness
condition on the edge couplings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path

open scoped ENNReal
open Weight

structure Chain (V D M : Type) [AddCommMonoid M] where
  s : D → V
  t : D → V
  base : V → M
  edge : D → Weight M
  degree : M →+ ℕ
  rise : ∀ x, degree (base x) = 1

namespace Chain

variable {V D M : Type} [AddCommMonoid M] [DecidableEq V] [Fintype D] (C : Chain V D M)

/-- One vertex visited, with the half factor of the pairing rule. -/
def site (x : V) : Weight M := scalar 2⁻¹ * point (C.base x)

def next (x : V) (F : V → Weight M) : Weight M :=
  ∑ d, if C.s d = x then C.edge d * F (C.t d) else 0

/-- Weights of walks of a prescribed length from x to y. -/
def exactLength (y : V) : ℕ → V → Weight M
  | 0, x => C.site x * (if x = y then 1 else 0)
  | n + 1, x => C.site x * C.next x (exactLength y n)

def kernel (x y : V) : Weight M := series fun n => C.exactLength y n x

theorem next_series (x : V) (p : ℕ → V → Weight M) :
    C.next x (fun y => series fun n => p n y) = series (fun n => C.next x (p n)) := by
  refine Weight.ext _ _ fun F => ?_
  simp only [next, series_read, sum_read]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : C.s d = x
  · simp only [hd, ite_true, mul_series, series_read]
  · simp [hd]

theorem kernel_eq (x y : V) :
    C.kernel x y = C.site x * ((if x = y then 1 else 0) +
      C.next x (fun z => C.kernel z y)) := by
  rw [mul_add, kernel, series_succ, exactLength]
  simp only [kernel, next_series, mul_series, exactLength]

theorem next_mul (x : V) (F : V → Weight M) (R : Weight M) :
    C.next x (fun y => F y * R) = C.next x F * R := by
  simp only [next, Finset.sum_mul, ite_mul, zero_mul, mul_assoc]

theorem next_sum {ι : Type} (x : V) (S : Finset ι) (F : ι → V → Weight M) :
    C.next x (fun y => ∑ i ∈ S, F i y) = ∑ i ∈ S, C.next x (F i) := by
  simp only [next]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp [*, Finset.mul_sum]

/-- Cutoffs of the degree separate arbitrary weights. In the recursive term
the next test has a strictly smaller cutoff. -/
theorem unique {U F G : V → Weight M}
    (hF : ∀ x, F x = C.site x * (U x + C.next x F))
    (hG : ∀ x, G x = C.site x * (U x + C.next x G)) : F = G := by
  have h (n : ℕ) (x : V) (H : M → ℝ≥0∞) (hH : ∀ m, n ≤ C.degree m → H m = 0) :
      (F x).read H = (G x).read H := by
    induction n generalizing x H with
    | zero =>
      rw [show H = fun _ => 0 from funext fun m => hH m (Nat.zero_le _), read_nil, read_nil]
    | succ n ih =>
      rw [hF x, hG x]
      simp only [site, mul_read, scalar_read, zero_add, point_read, add_read,
        next, sum_read]
      refine congrArg (_ * ·) (congrArg (_ + ·) (Finset.sum_congr rfl fun d _ => ?_))
      split_ifs
      · simp only [mul_read]
        exact congrArg (C.edge d).read (funext fun k => ih (C.t d) _ fun m hm =>
          hH _ (by simp only [map_add, C.rise]; omega))
      · rfl
  classical
  funext x
  refine mass_ext _ _ fun m => h (C.degree m + 1) x _ ?_
  intro k hk
  have : m ≠ k := by
    intro he
    subst k
    omega
  simp [this]

variable [Fintype V]

theorem solve {U F : V → Weight M}
    (hF : ∀ x, F x = C.site x * (U x + C.next x F)) (x : V) :
    F x = ∑ y, C.kernel x y * U y := by
  let G (x : V) := ∑ y, C.kernel x y * U y
  suffices F = G from congrFun this x
  apply C.unique hF
  intro z
  simp only [G]
  rw [C.next_sum z Finset.univ (fun y r => C.kernel r y * U y)]
  conv_lhs =>
    arg 2
    ext y
    rw [C.kernel_eq z y, mul_assoc, add_mul, mul_add]
  simp only [Finset.sum_add_distrib, next_mul, ite_mul, one_mul, zero_mul, ← Finset.mul_sum]
  simp [mul_add]

end Chain
end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path
end

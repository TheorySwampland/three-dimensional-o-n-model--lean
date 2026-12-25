module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Direction
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination.Lattice
import Mathlib.Tactic

/-! The conditional first and second moments of the root spin in the finite graph.
The covariance estimate in the field of the observed spins applies in every direction
orthogonal to the first moment, as in plateau/hit.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open Filter Function MeasureTheory Stiffness Stiffness.Predict LayerBridge.Capacity
open LeeYang (mean)
open Markov (spins off rest vectors)
open Far.Domination (pole kernel)
open scoped InnerProductSpace Topology

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ}
  {S : Finset V} {x : V}

/-- The magnetic prediction in the coordinates of the spin. -/
def magnet (J : V → V → ℝ) (S : Finset V) (x : V) (σ : V → Spin N) (a : Fin N) : ℝ :=
  given J 0 S (coord (pole a) x) σ

/-- The predicted second moments, including the trace. -/
def second (J : V → V → ℝ) (S : Finset V) (x : V) (σ : V → Spin N) (a b : Fin N) : ℝ :=
  given J 0 S (fun η => coord (pole a) x η * coord (pole b) x η) σ

theorem continuous_magnet (a : Fin N) : Continuous fun σ => magnet J S x σ a :=
  continuous_given S (continuous_coord _ _)

theorem continuous_second (a b : Fin N) : Continuous fun σ => second J S x σ a b :=
  continuous_given S ((continuous_coord _ _).fun_mul (continuous_coord _ _))

theorem second_symm (σ : V → Spin N) (a b : Fin N) : second J S x σ a b = second J S x σ b a := by
  simp only [second, mul_comm]

omit [Fintype V] [DecidableEq V] in
theorem spin_trace (x : V) (σ : V → Spin N) :
    ∑ a, coord (pole a) x σ * coord (pole a) x σ = 1 := by
  simp only [coord, Far.Domination.inner_axis, ← sq, ← EuclideanSpace.real_norm_sq_eq,
    norm_eq_of_mem_sphere, one_pow]

theorem second_trace (σ : V → Spin N) : ∑ a, second J S x σ a a = 1 := by
  unfold second
  rw [← given_sum _ (F := fun a η => coord (pole a) x η * coord (pole a) x η)
    (fun a => (continuous_coord _ _).fun_mul (continuous_coord _ _))]
  simp only [spin_trace]
  exact given_of_dependsOn (fun _ _ _ => rfl) σ

omit [Fintype V] [DecidableEq V] in
theorem coord_sum (x : V) (u : Fin N → ℝ) (η : V → Spin N) :
    coord (WithLp.toLp 2 u) x η = ∑ a, u a * coord (pole a) x η := by
  simp only [coord, Far.Domination.inner_axis]
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem given_coord (u : Fin N → ℝ) (σ : V → Spin N) :
    given J 0 S (coord (WithLp.toLp 2 u) x) σ = ∑ a, u a * magnet J S x σ a := by
  rw [show coord (WithLp.toLp 2 u) x = _ from funext (coord_sum x u)]
  rw [given_sum _ (F := fun a η => u a * coord (pole a) x η)
    (fun a => continuous_const.fun_mul (continuous_coord _ _))]
  simp only [given_const_mul, magnet]

theorem given_square (u : Fin N → ℝ) (σ : V → Spin N) :
    given J 0 S (fun η => coord (WithLp.toLp 2 u) x η * coord (WithLp.toLp 2 u) x η) σ =
      form (second J S x σ) u := by
  let F (a b : Fin N) (η : V → Spin N) := u a * u b * (coord (pole a) x η * coord (pole b) x η)
  have hc (a b) : Continuous (F a b) := continuous_const.fun_mul
    ((continuous_coord _ _).fun_mul (continuous_coord _ _))
  have h1 (η : V → Spin N) :
      coord (WithLp.toLp 2 u) x η * coord (WithLp.toLp 2 u) x η = ∑ a, ∑ b, F a b η := by
    rw [coord_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by unfold F; ring
  simp only [h1]
  rw [given_sum _ (F := fun a η => ∑ b, F a b η)
    (fun a => continuous_finsetSum _ fun b _ => hc a b)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [given_sum _ (hc a)]
  exact Finset.sum_congr rfl fun b _ => given_const_mul _ _ _

/-- Covariance comparison off the direction of the predicted spin. -/
theorem second_le (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) (hx : x ∉ S)
    (σ : V → Spin N) (u : Fin N → ℝ) (hu : ∑ a, u a * magnet J S x σ a = 0) :
    form (second J S x σ) u ≤ (∑ a, u a ^ 2) * kernel J S x x σ := by
  let v : SpinSpace N := WithLp.toLp 2 u
  have hv : ‖v‖ * ‖v‖ = ∑ a, u a ^ 2 := by rw [← sq, EuclideanSpace.real_norm_sq_eq]
  have h := (le_abs_self _).trans (covariance_le (J := off J (S : Set V)) (h := rest J 0 S (vectors σ))
    (fun z w => by simp only [off, hJ z w, or_comm]) (Markov.off_nonneg hJ0 _) x x v v)
  have he (η : V → Spin N) : coord v x (splice S η σ) = coord v x η := by
    simp [coord, splice, hx]
  rw [← given_coord, given_eq_mean hJ] at hu
  rw [← given_square, given_eq_mean hJ]
  change mean _ (fun η => coord v x (splice S η σ) * coord v x (splice S η σ)) ≤ _
  change mean _ (fun η => coord v x (splice S η σ)) = 0 at hu
  simp only [he] at hu ⊢
  rw [LeeYang.covariance, energyOf_eq_spins, hv] at h
  change mean _ (fun η => coord v x η * coord v x η) - mean _ (coord v x) * mean _ (coord v x) ≤ _ at h
  rwa [hu, zero_mul, sub_zero] at h

/-- Averaging the open kernel in the field gives the mass of paths avoiding the set. -/
theorem mean_avoid (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) (hx : x ∉ S) :
    mean (spins J 0) (kernel (N := N) J S x x) = avoidKernel (N := N) J 0 S x x := by
  have h := Far.Domination.mean_kernel (N := N) (F := fun _ => 1) hJ hJ0 continuous_const
    (fun _ _ _ => rfl) hx x
  simp only [one_mul] at h
  rw [avoidKernel, Markov.avoiding, ite_eq_right (by simpa using hx)]
  exact (eq_div_iff (vacuum_pos fun _ => one_ne_zero).ne').mpr ((mul_comm _ _).trans h)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end

module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Ghost
import Mathlib.Tactic

/-! The symmetric torus table and the splitting of the periodic action by color. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

open FixedCenter.Large.Sign (load energy)

variable [AddCommGroup T] [Fintype T] [DecidableEq T] {β h : ℝ} {p : Site →+ T}

omit [Fintype T] in
theorem interaction_symm (β : ℝ) (p : Site →+ T) :
    ∀ i j, interaction β p i j = interaction β p j i := by
  intro i j
  exact Finset.sum_congr rfl fun d _ => add_comm _ _

omit [Fintype T] in
theorem interaction_nonneg {β : ℝ} (hβ : 0 ≤ β) (p : Site →+ T) :
    ∀ i j, 0 ≤ interaction β p i j := by
  intro i j
  refine Finset.sum_nonneg fun d _ => add_nonneg ?_ ?_ <;> split <;> first | exact hβ | exact le_rfl

theorem interaction_energy (β : ℝ) (p : Site →+ T) (y : T → ℝ) :
    energy (interaction β p) y = β * ∑ i, ∑ d : Fin 3, y i * y (i + p (Pi.single d 1)) := by
  let f := fun i j : T => ∑ d : Fin 3,
    (if i + p (Pi.single d 1) = j then β else 0) * (y i * y j)
  have hf (i j) : interaction β p i j * (y i * y j) = f i j + f j i := by
    simp only [interaction, Finset.sum_mul, f, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  have hu (i) : ∑ j, f i j = β * ∑ d : Fin 3, y i * y (i + p (Pi.single d 1)) := by
    unfold f
    rw [Finset.sum_comm, Finset.mul_sum]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [energy, hf, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => f j i)]
  simp only [hu, ← Finset.mul_sum]
  ring

theorem action_split (β : ℝ) (p : Site →+ T) (h : ℝ) (σ : T → Spin N) :
    action β p h σ = energy (interaction β p) (axis σ) + load (fun _ => h) (axis σ) +
      ∑ k ∈ Finset.univ.erase 0, energy (interaction β p) (fun i => (σ i).val k) := by
  have hu : β * torusEnergy p σ =
      ∑ k, energy (interaction β p) (fun i => (σ i).val k) := by
    simp only [interaction_energy, ← Finset.mul_sum _ _ β]
    congr 1
    unfold torusEnergy
    rw [Finset.sum_comm (f := fun k i => ∑ d : Fin 3, (σ i).val k * (σ (i + p (Pi.single d 1))).val k)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [PiLp.inner_apply, mul_comm]
  rw [action, hu, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N))]
  unfold axis
  simp only [load, ← Finset.mul_sum]
  ring

omit [DecidableEq T] in
theorem continuous_action : Continuous (action (N:=N) β p h) :=
  (continuous_const.mul (continuous_torusEnergy N p)).add
    (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp continuous_axis))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end

module

public import ONModel3D.StatisticalMechanics.Cylinder.High.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Direction.Pole
public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Axis
public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Given
import Mathlib.Tactic

/-! On a finite quotient count the two orientations of every physical edge, with multiplicities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N L b d : ℕ+} {β ρ m δ h ε : ℝ}

open Direction (north)
open Stiffness
open QuantumFieldTheory.SpinField.Critical.Activation (total)
open FixedCenter.Large (action)

variable {T : Type} [AddCommGroup T] [DecidableEq T]

def J (β : ℝ) (p : Site →+ T) (x y : T) : ℝ :=
  ∑ i : Fin 3, ((if y = x + p (Pi.single i 1) then β else 0) +
    (if x = y + p (Pi.single i 1) then β else 0))

theorem J_symm (β : ℝ) (p : Site →+ T) (x y : T) : J β p x y = J β p y x :=
  Finset.sum_congr rfl fun _ _ => add_comm _ _

theorem J_nonneg (hβ : 0 ≤ β) (p : Site →+ T) (x y : T) : 0 ≤ J β p x y :=
  Finset.sum_nonneg fun _ _ => add_nonneg (by split_ifs <;> first | exact hβ | exact le_rfl)
    (by split_ifs <;> first | exact hβ | exact le_rfl)

theorem J_ne {p : Site →+ T} {x y : T} (hne : J β p x y ≠ 0) :
    ∃ i : Fin 3, y = x + p (Pi.single i 1) ∨ x = y + p (Pi.single i 1) := by
  by_contra hn
  push Not at hn
  exact hne (Finset.sum_eq_zero fun i _ => by simp only [ite_eq_right (hn i).1,
    ite_eq_right (hn i).2, add_zero])

variable [Fintype T]

theorem J_sum (β : ℝ) (p : Site →+ T) (x : T) : ∑ y, J β p x y = 6*β := by
  unfold J
  rw [Finset.sum_comm]
  have he (y : T) (i : Fin 3) : x = y + p (Pi.single i 1) ↔ x - p (Pi.single i 1) = y :=
    sub_eq_iff_eq_add.symm
  simp [Finset.sum_add_distrib, he]
  ring

theorem J_pair (β : ℝ) (p : Site →+ T) {F : T → T → ℝ} (hf : ∀ x y, F x y = F y x) :
    (∑ x, ∑ y, J β p x y * F x y) / 2 = β * ∑ x, ∑ i : Fin 3, F x (x+p (Pi.single i 1)) := by
  have hs : (∑ x, ∑ y, ∑ i : Fin 3, (if y = x + p (Pi.single i 1) then β else 0) * F x y) =
      β * ∑ x, ∑ i : Fin 3, F x (x+p (Pi.single i 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    simp [ite_mul, Finset.mul_sum]
  have hr : (∑ x, ∑ y, ∑ i : Fin 3, (if x = y + p (Pi.single i 1) then β else 0) * F x y) =
      β * ∑ x, ∑ i : Fin 3, F x (x+p (Pi.single i 1)) := by
    rw [Finset.sum_comm]
    refine Eq.trans ?_ hs
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun _ _ => by rw [hf y x]
  simp only [J, Finset.sum_mul, add_mul, Finset.sum_add_distrib, hs, hr]
  ring

theorem spins_eq (β h : ℝ) (p : Site →+ T) (σ : T → Spin N) :
    Markov.spins (J β p) (fun _ => h • (north N).val) σ =
      action β p σ + h * total 0 σ := by
  rw [Markov.spins, Predict.action, J_pair β p (fun _ _ => real_inner_comm _ _)]
  simp only [action, PhaseDiagram.torusEnergy, Markov.vectors, real_inner_smul_left, total,
    Direction.north, EuclideanSpace.inner_single_left, map_one, one_mul, ← Finset.mul_sum]

theorem kernel_eq {j : Fin N} (hj : j ≠ 0) (β h : ℝ) (p : Site →+ T) (x y : T) :
    Predict.openKernel (J β p) (fun _ => h • (north N).val) x y =
      Slab.torusKernel 0 j β h p (y-x) := by
  let e := EuclideanSpace.single j (1:ℝ)
  have he : ∀ _ : T, ⟪e, h • (north N).val⟫_ℝ = 0 := by
    intro _
    simp [e, EuclideanSpace.inner_single_left, Direction.north_apply, hj]
  have hp := Predict.mean_pair (h := fun _ => h • (north N).val) (J_symm β p) he e x y
  rw [Predict.energyOf_eq_spins, show Markov.spins (J β p)
      (fun _ => h • (north N).val) = fun σ => action β p σ + h * total 0 σ by
        funext σ; exact spins_eq β h p σ, Twist.mean_field] at hp
  rw [← Slab.kernel_shift, Slab.kernel_eq_fieldLaw]
  simpa [e, EuclideanSpace.inner_single_left] using hp.symm

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High
end

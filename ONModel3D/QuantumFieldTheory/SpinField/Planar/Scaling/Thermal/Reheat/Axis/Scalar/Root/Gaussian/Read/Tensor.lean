module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Level
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Entry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The tensor of a net is read by separated outer spins with a limit on every
realization of a law. The limit depends on the law, the spacing of the net
in the unit of the realization and the outer points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation
open Stress (position direction)
open Stress.Fixed
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C ρ : ℝ} {t : Spacing}

/-- The readings of a family of observables converge for all outer points at
the given distance. -/
def Settles (S : LatticeFamily) (Q : FieldLaw 2) (t : Spacing) (ρ : ℝ)
    (Y : Length.Band → ℝ → SpinConfiguration 2 → ℝ) : Prop :=
  ∀ (n : ℕ) (l : Fin n → Fin 2) (y : Config 2 n), Apart (2*ρ) y → ∃ V : ℝ,
    ∀ r : WideRow S Q y t, Tendsto (fun j => entry (r.b j) (r.z j) (Y (r.b j) (r.ℓ j)) l (r.w j))
      atTop (𝓝 V)

variable {Y Z : Length.Band → ℝ → SpinConfiguration 2 → ℝ}

theorem WideRow.positive {n : ℕ} {y : Config 2 n} (r : WideRow S Q y t) :
    ∀ᶠ j in atTop, 0 < r.ℓ j := by
  filter_upwards [r.size.eventually_const_lt t.property] with j hj
  exact pos_of_mul_pos_right hj (r.a j).property.le

theorem Settles.add (hY : Settles S Q t ρ Y) (hZ : Settles S Q t ρ Z)
    (hYc : ∀ b ℓ, 0 < ℓ → Continuous (Y b ℓ)) (hZc : ∀ b ℓ, 0 < ℓ → Continuous (Z b ℓ)) :
    Settles S Q t ρ (fun b ℓ σ => Y b ℓ σ + Z b ℓ σ) := by
  intro n l y hy
  obtain ⟨V,hV⟩ := hY n l y hy
  obtain ⟨U,hU⟩ := hZ n l y hy
  refine ⟨V+U,fun r => ((hV r).add (hU r)).congr' (r.positive.mono fun j hj => ?_)⟩
  exact (entry_add (r.b j) (r.z j) (hYc _ _ hj) (hZc _ _ hj) l (r.w j)).symm

theorem Settles.smul (hY : Settles S Q t ρ Y) (a : ℝ) :
    Settles S Q t ρ (fun b ℓ σ => a * Y b ℓ σ) := by
  intro n l y hy
  obtain ⟨V,hV⟩ := hY n l y hy
  exact ⟨a*V,fun r => ((hV r).const_mul a).congr fun j =>
    (entry_smul (r.b j) (r.z j) a _ l (r.w j)).symm⟩

theorem Settles.zero : Settles S Q t ρ (fun _ _ _ => 0) := by
  intro n l y _
  refine ⟨0,fun r => tendsto_const_nhds.congr fun j => ?_⟩
  simp [entry]

theorem Settles.sum {ι : Type*} (s : Finset ι) {F : ι → Length.Band → ℝ → SpinConfiguration 2 → ℝ}
    (h : ∀ i ∈ s, Settles S Q t ρ (F i)) (hc : ∀ i ∈ s, ∀ b ℓ, 0 < ℓ → Continuous (F i b ℓ)) :
    Settles S Q t ρ (fun b ℓ σ => ∑ i ∈ s, F i b ℓ σ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Settles.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
        fun j hj => hc j (Finset.mem_insert_of_mem hj))
      (hc i (Finset.mem_insert_self _ _)) fun b ℓ hℓ => continuous_finsetSum _ fun j hj =>
        hc j (Finset.mem_insert_of_mem hj) b ℓ hℓ

theorem Settles.internal (hY : Settles S Q t ρ Y) (hYc : ∀ b ℓ, 0 < ℓ → Continuous (Y b ℓ)) :
    Settles S Q t ρ (fun b ℓ => internalAverage (Y b ℓ)) := by
  intro n l y hy
  choose V hV using fun p => hY n p y hy
  refine ⟨∑ p, averageCoefficient l p * V p,fun r => ?_⟩
  refine (tendsto_finsetSum Finset.univ fun p _ => (hV p r).const_mul
    (averageCoefficient l p)).congr' (r.positive.mono fun j hj => ?_)
  exact (entry_internal (r.b j) (r.z j) (hYc _ _ hj) l (r.w j)).symm

theorem Settles.turn (hY : Settles S Q t ρ Y) (hYc : ∀ b ℓ, 0 < ℓ → Continuous (Y b ℓ))
    (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    Settles S Q t ρ (fun b ℓ σ => Y b ℓ (σ ∘ signedPermutation π (direction ∘ s))) := by
  intro n l y hy
  let q := signedPermutation π.symm (direction ∘ (s ∘ π.symm))
  obtain ⟨V,hV⟩ := hY n l (turnPoint π.symm (s ∘ π.symm) ∘ y) (hy.turn _ _)
  refine ⟨V,fun r => ?_⟩
  let r' : WideRow S Q (turnPoint π.symm (s ∘ π.symm) ∘ y) t := {
    b := r.b, a := r.a, z := r.z, w := fun j => q ∘ r.w j, real := r.real
    near := by
      have h : Continuous fun v : Config 2 n => turnPoint π.symm (s ∘ π.symm) ∘ v :=
        continuous_pi fun i => (turnPoint_continuous _ _).comp (continuous_apply i)
      refine ((h.tendsto y).comp r.near).congr fun j => ?_
      funext i
      exact (position_turn (r.a j) π.symm (s ∘ π.symm) (r.w j i)).symm
    ℓ := r.ℓ, size := r.size }
  refine (hV r').congr' (r.positive.mono fun j hj => ?_)
  exact (entry_turn (r.b j) (r.z j) (hYc _ _ hj) π s l (r.w j)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining.Outside
public import Mathlib.MeasureTheory.Function.L2Space
import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Limit

/-! The true exterior projection of a centered nearest-neighbour heat
bond. It is represented by a continuous function of the boundary spins,
and as an L² vector it has the same norm at every center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Critical.Tail.Joining (outside)
open scoped InnerProductSpace

abbrev State := ProbabilityMeasure (SpinConfiguration 2)
abbrev Vector (ν : State) := Lp ℝ 2 ν.toMeasure

variable (ν : State)

/-- The two sites of the heat bond with initial point `z`. -/
def edge (z : Site) : Finset Site := {z, z + Pi.single 0 1}

theorem edge_depends (z : Site) : DependsOn (Unit.U ν z) (edge z : Set Site) := by
  intro σ τ h
  exact congrArg (· - readings ν (bondValue 2 (z,0))) ((Unit.bond_local ν z).dependsOn
    (by simpa [edge] using h))

theorem edge_subset {r : ℝ} (hr : 1 < r) (z : Site) : edge z ⊆ move z (ball r) := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | h
  · simpa using (mem_move (Λ := ball r) x 0).mpr (zero_mem_ball (zero_lt_one.trans hr))
  · rw [Finset.mem_singleton.mp h]
    exact (mem_move _ _).mpr (step_mem_ball hr 0)

@[simp] theorem move_zero (A : Finset Site) : move 0 A = A := by
  ext x
  simpa using mem_move (Λ := A) 0 x

/-- Conditional expectation given the full spins outside the translated
open Euclidean ball. -/
def wall (r : ℝ) (z : Site) : C(SpinConfiguration 2,ℝ) :=
  ⟨_, continuous_resample betaChi (move z (ball r)) (Unit.U ν z)⟩

def P (r : ℝ) (z : Site) : Vector ν := ContinuousMap.toLp 2 ν.toMeasure ℝ (wall ν r z)

/-- The intrinsic one-end normalization from comparison/thermal.md. -/
def D (r : ℝ) : ℝ := ‖P ν r 0‖

theorem wall_apply (r : ℝ) (z : Site) (σ : SpinConfiguration 2) :
    wall ν r z σ = resample betaChi (move z (ball r)) (Unit.U ν z) σ := rfl

theorem wall_origin (r : ℝ) (σ : SpinConfiguration 2) :
    wall ν r 0 σ = resample betaChi (ball r) (Unit.U ν 0) σ := by
  rw [wall_apply, move_zero]

theorem wall_depends {r : ℝ} (hr : 1 < r) (z : Site) :
    DependsOn (wall ν r z) (↑(neighborhood (move z (ball r)) \ move z (ball r)) : Set Site) := by
  obtain ⟨F,hF⟩ := Stiffness.Decouple.exists_observe (edge_depends ν z)
  have h := Stiffness.Window.dependsOn_resample betaChi (edge_subset hr z) F
  rw [hF] at h
  exact h

theorem inner_P (r s : ℝ) (x y : Site) :
    ⟪P ν r x, P ν s y⟫_ℝ = ∫ σ, wall ν r x σ * wall ν s y σ ∂ν.toMeasure := by
  rw [real_inner_comm, P, P, ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply, star_trivial]

theorem D_sq (r : ℝ) : D ν r ^ 2 = ∫ σ, wall ν r 0 σ ^ 2 ∂ν.toMeasure := by
  rw [D, ← real_inner_self_eq_norm_sq, inner_P]
  simp only [sq]

variable {ν}

theorem wall_condExp (hν : IsFreeBoundaryState betaChi ν) (r : ℝ) (z : Site) :
    ⇑(wall ν r z) =ᵐ[ν.toMeasure]
      ν.toMeasure[⇑(Unit.U ν z) | outside 2 (move z (ball r))] :=
  Critical.Tail.Joining.resample_condExp (NonGaussian.Threshold.state_of_free hν).gibbs _ _

theorem wall_shift (hν : IsFreeBoundaryState betaChi ν) (r : ℝ) (z : Site)
    (σ : SpinConfiguration 2) : wall ν r 0 (shift z σ) = wall ν r z σ := by
  have ht := (NonGaussian.Threshold.state_of_free hν).stationary
  have hu : (Unit.U ν 0).comp ⟨_, continuous_shift z⟩ = Unit.U ν z := by
    ext τ
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Unit.U, ContinuousMap.sub_apply,
      ContinuousMap.const_apply, readings_bondValue ht, bondValue_apply, target, shift,
      zero_add, add_zero]
  rw [wall_origin, resample_shift, hu, wall_apply]

theorem norm_P (hν : IsFreeBoundaryState betaChi ν) (r : ℝ) (z : Site) :
    ‖P ν r z‖ = D ν r := by
  have ht := (NonGaussian.Threshold.state_of_free hν).stationary
  have he := integral_translate z ν (F := fun σ => wall ν r 0 σ ^ 2)
    ((wall ν r 0).continuous.pow 2)
  rw [(translationInvariant_iff _).mp ht z] at he
  simp only [wall_shift hν] at he
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_P, inner_P]
  simpa only [sq] using he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Moment
public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Magnetization

/-! Split tests and fields into their finitely many real coordinates. Both
directions on fields are continuous for the strong dual topologies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open ConstructiveQFT.Model.Ising3D.ScalingLimit (TemperedField)
open QFTInfra.Foundation
open scoped InnerProductSpace

variable {N : ℕ+}

/-- Read the i-th scalar coordinate of a vector test. -/
def projectTest (i : Fin N) : SpinTest N →L[ℝ] RealTest :=
  SchwartzMap.postcompCLM (EuclideanSpace.proj i)

theorem projectTest_apply (i : Fin N) (f : SpinTest N) (x : Point 2) :
    projectTest i f x = f x i := rfl

theorem project_component (i j : Fin N) (f : RealTest) :
    projectTest i (componentTest j f) = if i = j then f else 0 := by
  ext x
  by_cases h : i = j <;> simp [projectTest_apply, h]

theorem sum_component_project (f : SpinTest N) :
    ∑ i, componentTest i (projectTest i f) = f := by
  apply SchwartzMap.ext
  intro x
  rw [sum_apply]
  apply PiLp.ext
  intro i
  change EuclideanSpace.proj i (∑ j, componentTest j (projectTest j f) x) = f x i
  rw [map_sum]
  change (∑ j, projectTest i (componentTest j (projectTest j f)) x) = f x i
  rw [Finset.sum_eq_single i]
  · rw [project_component, ite_eq_left rfl, projectTest_apply]
  · intro j _ h
    rw [project_component, ite_eq_right h.symm]
    rfl
  · simp

theorem inner_componentTest (i : Fin N) (f : RealTest) (x : Point 2) (v : SpinSpace N) :
    ⟪componentTest i f x, v⟫_ℝ = f x * v i := by
  simp [real_inner_smul_left, EuclideanSpace.inner_single_left]

/-- Restrict a field to one component of the test space. -/
def component (i : Fin N) : Field N →L[ℝ] TemperedField :=
  let L : RealTest →L[ℝ] SpinTest N := SchwartzMap.postcompCLM
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ)))
  L.precomp ℝ

theorem component_apply (i : Fin N) (ω : Field N) (f : RealTest) :
    component i ω f = ω (componentTest i f) := rfl

/-- Synthesis uses the scalar distributions on one sample, with no
independence assumption. -/
def assemble (u : Fin N → TemperedField) : Field N :=
  ∑ i, (projectTest i).precomp ℝ (u i)

theorem assemble_apply (u : Fin N → TemperedField) (f : SpinTest N) :
    assemble u f = ∑ i, u i (projectTest i f) := by
  rw [assemble, sum_apply]
  rfl

theorem continuous_assemble (N : ℕ+) : Continuous (assemble (N := N)) :=
  continuous_finsetSum _ fun i _ =>
    ((projectTest i).precomp ℝ).continuous.comp (continuous_apply i)

@[simp] theorem assemble_component (ω : Field N) :
    assemble (fun i => component i ω) = ω := by
  ext f
  rw [assemble_apply]
  simp only [component_apply, ← map_sum, sum_component_project]

@[simp] theorem component_assemble (i : Fin N) (u : Fin N → TemperedField) :
    component i (assemble u) = u i := by
  ext f
  simp [component_apply, assemble_apply, project_component, apply_ite]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end

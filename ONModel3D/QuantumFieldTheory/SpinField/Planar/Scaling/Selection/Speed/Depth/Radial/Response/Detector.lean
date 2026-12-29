module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate.Definition
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A separating family of real tests can be restricted to one finite
collection on a finite-dimensional space of responses. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem finite_detector [FiniteDimensional ℝ V] (R : Separate.Test → V →ₗ[ℝ] ℝ)
    (hR : ∀ v, (∀ i, R i v = 0) → v = 0) :
    ∃ D : Finset Separate.Test, Function.Injective (LinearMap.pi (fun i : ↥D => R i.val)) := by
  classical
  let W (D : Finset Separate.Test) := LinearMap.ker (LinearMap.pi (fun i : ↥D => R i.val))
  have mem (D : Finset Separate.Test) (v : V) : v ∈ W D ↔ ∀ i ∈ D, R i v = 0 := by
    simp only [W, LinearMap.ker_pi, Submodule.mem_iInf, LinearMap.mem_ker]
    exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.val i.property⟩
  let d (D : Finset Separate.Test) := Module.finrank ℝ (W D)
  have hex : ∃ n, ∃ D, d D = n := ⟨_, ∅, rfl⟩
  obtain ⟨D, hD⟩ := Nat.find_spec hex
  have hmin (E : Finset Separate.Test) : d D ≤ d E :=
    hD.le.trans (Nat.find_min' hex ⟨E, rfl⟩)
  refine ⟨D, LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr ?_)⟩
  intro v hv
  refine (Submodule.mem_bot ℝ).mpr (hR v fun i => ?_)
  have hle : W (insert i D) ≤ W D := fun x hx =>
    (mem D x).mpr fun j hj => (mem (insert i D) x).mp hx j (Finset.mem_insert_of_mem hj)
  have he := Submodule.eq_of_le_of_finrank_le hle (hmin (insert i D))
  have hv' : v ∈ W (insert i D) := he.symm ▸ (show v ∈ W D from hv)
  exact (mem (insert i D) v).mp hv' i (Finset.mem_insert_self i D)

/-- Collect the readings at one common step length. -/
def stepResponse (D : Finset Separate.Test) (R : Separate.Test → V →ₗ[ℝ] ℝ) (ℓ : ℝ) :
    V →ₗ[ℝ] (↥D → ℝ) :=
  ℓ • LinearMap.pi (fun i : ↥D => R i.val)

@[simp] theorem stepResponse_apply (D : Finset Separate.Test)
    (R : Separate.Test → V →ₗ[ℝ] ℝ) (ℓ : ℝ) (v : V) (i : ↥D) :
    stepResponse D R ℓ v i = ℓ * R i.val v := rfl

theorem stepResponse_injective {D : Finset Separate.Test} {R : Separate.Test → V →ₗ[ℝ] ℝ}
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hD : Function.Injective (LinearMap.pi (fun i : ↥D => R i.val))) :
    Function.Injective (stepResponse D R ℓ) := by
  intro v w hvw
  apply hD
  funext i
  have he := congrFun hvw i
  simp only [stepResponse_apply] at he
  exact mul_left_cancel₀ hℓ.ne' he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial
end

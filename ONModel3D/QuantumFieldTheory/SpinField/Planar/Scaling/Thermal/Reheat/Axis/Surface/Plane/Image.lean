module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Nested
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Equicontinuity

/-! Strong convergence on cylinder atoms suffices for the
once-advanced image of an arbitrary vector on a fixed row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row)
open Light.Plane (atom atom_dense)
open Ultra
open scoped NNReal

variable (β : Band)

def rowImage (X : operators Wave.Layer) (i : ℕ) (x : Whole β) (q : ℕ × ℕ) : Whole β :=
  step β ((restrict β (i, q)).adjoint (X.val (i, q) (restrict β (i, q) x)))

theorem rowImage_bound (X : operators Wave.Layer) (i : ℕ) (x : Whole β) (q : ℕ × ℕ) :
    ‖rowImage β X i x q‖ ≤ ‖X.val (i, q)‖ * ‖x‖ := by
  let R := restrict β (i, q)
  let T := X.val (i, q)
  have hr : ‖R x‖ ≤ ‖x‖ :=
    (R.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (restrict_bound β (i, q)))
  have hb : ‖R.adjoint (T (R x))‖ ≤ ‖T (R x)‖ :=
    (R.adjoint.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (back_bound β (i, q)))
  calc
    _ ≤ ‖R.adjoint (T (R x))‖ :=
      ((step β).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (step_norm β))
    _ ≤ ‖T (R x)‖ := hb
    _ ≤ ‖T‖ * ‖R x‖ := T.le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (norm_nonneg _)
attribute [local irreducible] restrict

/-- A bounded family of row readings has a strong limit on the whole plane
when it converges on every cylinder vector. -/
theorem rowImage_limit_of_atoms (W : Ultrafilter (ℕ × ℕ)) (X : operators Wave.Layer) (i : ℕ)
    (h : ∀ (s : Finset Bit) (z : Row s), ∃ y, Tendsto (rowImage β X i (atom (XY.freeState β) z)) W (𝓝 y))
    (x : Whole β) : ∃ y, Tendsto (rowImage β X i x) W (𝓝 y) := by
  let T (q : ℕ × ℕ) : Whole β →L[ℂ] Whole β :=
    (step β).comp ((restrict β (i, q)).adjoint.comp ((X.val (i, q)).comp (restrict β (i, q))))
  obtain ⟨C, hC⟩ := X.property
  have hT (q : ℕ × ℕ) : ‖T q‖ ≤ |C| := by
    refine (T q).opNorm_le_bound (abs_nonneg C) fun y => ?_
    exact (rowImage_bound β X i y q).trans
      (mul_le_mul_of_nonneg_right ((hC (i, q)).trans (le_abs_self C)) (norm_nonneg _))
  let L := (W : Filter (ℕ × ℕ)) ×ˢ (W : Filter (ℕ × ℕ))
  let D (p : (ℕ × ℕ) × (ℕ × ℕ)) : Whole β →L[ℂ] Whole β := T p.1 - T p.2
  have hiff (y : Whole β) :
      (∃ z, Tendsto (fun q => T q y) W (𝓝 z)) ↔ Tendsto (fun p => D p y) L (𝓝 0) := by
    rw [← cauchy_map_iff_exists_tendsto, IsUniformAddGroup.cauchy_map_iff_tendsto]
    exact and_iff_right (show (W : Filter (ℕ × ℕ)).NeBot from inferInstance)
  let M : ℝ≥0 := ⟨|C| + |C|, add_nonneg (abs_nonneg C) (abs_nonneg C)⟩
  have he : Equicontinuous (fun p y => D p y) := by
    refine (LipschitzWith.uniformEquicontinuous _ M (fun p => ?_)).equicontinuous
    refine (D p).lipschitzWith.weaken ?_
    change ‖T p.1 - T p.2‖ ≤ |C| + |C|
    exact (norm_sub_le (T p.1) (T p.2)).trans (add_le_add (hT p.1) (hT p.2))
  let R : Submodule ℂ (Whole β) :=
    { carrier := {y | ∃ z, Tendsto (fun q => T q y) W (𝓝 z)}
      zero_mem' := ⟨0, by simp only [map_zero, tendsto_const_nhds]⟩
      add_mem' := by
        rintro y z ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨a + b, by simpa only [map_add] using ha.add hb⟩
      smul_mem' := by
        rintro c y ⟨a, ha⟩
        exact ⟨c • a, by simpa only [map_smul] using ha.const_smul c⟩ }
  have hclosed : IsClosed (R : Set (Whole β)) := by
    have heq : (R : Set (Whole β)) = {y | Tendsto (fun p => D p y) L (𝓝 0)} :=
      Set.ext fun y => hiff y
    rw [heq]
    exact he.isClosed_setOfPred_tendsto continuous_const
  have hspan : (Submodule.span ℂ {y | ∃ (s : Finset Bit) (z : Row s), atom (XY.freeState β) z = y}).topologicalClosure ≤ R := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hclosed
    rintro _ ⟨s, z, rfl⟩
    exact h s z
  rw [atom_dense (XY.freeState β)] at hspan
  exact hspan (Submodule.mem_top (x := x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Row.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom.Dense
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Equicontinuity

/-! # Cylinder vectors suffice to test strong convergence in a row -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy Ultra
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Config Row)
open NonGaussian (betaChi)
open scoped Topology NNReal

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)

attribute [local irreducible] restrict

/-- A bounded family of row readings has a strong limit on the whole plane
when it converges on every cylinder vector. -/
theorem rowImage_limit_of_atoms (W : Ultrafilter (ℕ × ℕ)) (X : operators Wave.Layer) (i : ℕ)
    (h : ∀ (s : Finset Bit) (z : Row s), ∃ y, Tendsto (rowImage hν X i (atom ν z)) W (𝓝 y))
    (x : Whole ν) : ∃ y, Tendsto (rowImage hν X i x) W (𝓝 y) := by
  let T (q : ℕ × ℕ) : Whole ν →L[ℂ] Whole ν :=
    (step hν).comp ((restrict ν (i, q)).adjoint.comp ((X.val (i, q)).comp (restrict ν (i, q))))
  obtain ⟨C, hC⟩ := X.property
  have hT (q : ℕ × ℕ) : ‖T q‖ ≤ |C| := by
    refine (T q).opNorm_le_bound (abs_nonneg C) fun y => ?_
    exact (rowImage_bound hν X i y q).trans
      (mul_le_mul_of_nonneg_right ((hC (i, q)).trans (le_abs_self C)) (norm_nonneg _))
  let L := (W : Filter (ℕ × ℕ)) ×ˢ (W : Filter (ℕ × ℕ))
  let D (p : (ℕ × ℕ) × (ℕ × ℕ)) : Whole ν →L[ℂ] Whole ν := T p.1 - T p.2
  have hiff (y : Whole ν) :
      (∃ z, Tendsto (fun q => T q y) W (𝓝 z)) ↔ Tendsto (fun p => D p y) L (𝓝 0) := by
    rw [← cauchy_map_iff_exists_tendsto, IsUniformAddGroup.cauchy_map_iff_tendsto]
    exact and_iff_right (show (W : Filter (ℕ × ℕ)).NeBot from inferInstance)
  let M : ℝ≥0 := ⟨|C| + |C|, add_nonneg (abs_nonneg C) (abs_nonneg C)⟩
  have he : Equicontinuous (fun p y => D p y) := by
    refine (LipschitzWith.uniformEquicontinuous _ M (fun p => ?_)).equicontinuous
    refine (D p).lipschitzWith.weaken ?_
    change ‖T p.1 - T p.2‖ ≤ |C| + |C|
    exact (norm_sub_le (T p.1) (T p.2)).trans (add_le_add (hT p.1) (hT p.2))
  let R : Submodule ℂ (Whole ν) :=
    { carrier := {y | ∃ z, Tendsto (fun q => T q y) W (𝓝 z)}
      zero_mem' := ⟨0, by simp only [map_zero, tendsto_const_nhds]⟩
      add_mem' := by
        rintro y z ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨a + b, by simpa only [map_add] using ha.add hb⟩
      smul_mem' := by
        rintro c y ⟨a, ha⟩
        exact ⟨c • a, by simpa only [map_smul] using ha.const_smul c⟩ }
  have hclosed : IsClosed (R : Set (Whole ν)) := by
    have heq : (R : Set (Whole ν)) = {y | Tendsto (fun p => D p y) L (𝓝 0)} :=
      Set.ext fun y => hiff y
    rw [heq]
    exact he.isClosed_setOfPred_tendsto continuous_const
  have hspan : (Submodule.span ℂ {y | ∃ (s : Finset Bit) (z : Row s), atom ν z = y}).topologicalClosure ≤ R := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hclosed
    rintro _ ⟨s, z, rfl⟩
    exact h s z
  rw [atom_dense ν] at hspan
  exact hspan (Submodule.mem_top (x := x))

theorem physical_of_atom_rows {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)
    (hrow : ∀ X i B, rowOn W X i B → ∀ (s : Finset Bit) (z : Row s),
      ∃ y, Tendsto (rowImage hν X i (atom ν z)) W (𝓝 y)) :
    physical hν (nested_le U hW) ht ≤ core hν (nested_le U hW) t :=
  physical_of_rows hν hW ht fun X i B hB => rowImage_limit_of_atoms hν W X i (hrow X i B hB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end

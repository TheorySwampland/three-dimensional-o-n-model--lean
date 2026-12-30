module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Periodic.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Periodic.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Matrix.Flat.Pressure
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Matrix.Flat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Disjoint rectangular sheets have a pressure error proportional to
their number at one common width for all temperatures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Periodic

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Equator.Loop.Time
open Planar.Recovery.Plane.Pressure.Thermal (Network Shape Cell Gluing period)
open Planar.Recovery.Plane.Pressure.Thermal.Matrix (Layer network Vertex)
open scoped ComplexOrder Topology Matrix.Norms.L2Operator

variable (β : Length.Band)
open Planar.Recovery.Plane.Pressure.Thermal (sheetEquiv Sheet)
open Planar.Recovery.Plane.Pressure.Thermal.Matrix (flatSites flatEdges flat_sheet card_cells)

/-- A component with the standard coordinate shifts is the usual
rectangular torus in its Haar normalization. -/
theorem rectangular_partition (L b d : ℕ+) :
    partition β (network (X := Strip.Flat.Section b d) L (·+(1,0)) (·+(0,1))) Finset.univ =
      Light.Slab.Flat.full (β : ℝ) L b d := by
  exact tendsto_nhds_unique (Z_tendsto β (X := Strip.Flat.Section b d) L (·+(1,0)) (·+(0,1)))
    ((Strip.Flat.Z_tendsto β L b d).congr fun n => (Strip.Flat.trace_re β n L b d).symm)

/-- The log partition of the original-coordinate network with flat
gluing is the sum of its rectangular-torus log partitions. -/
theorem flat_value_eq {I : Type} [Fintype I] [DecidableEq I] (D : Shape I) (L : ℕ+) :
    value β (network L ((Gluing.flat D).step 0) ((Gluing.flat D).step 1)) Finset.univ =
      ∑ i, Real.log (Light.Slab.Flat.full (β : ℝ) L (D i 0) (D i 1)) := by
  let F (i : I) := network (X := Sheet D i) L (·+(1,0)) (·+(0,1))
  refine (value_sigma_congr β _ F (flatSites D L) (flatEdges D L) (fun _ => rfl) ?_).trans ?_
  · rintro ⟨⟨t,x⟩,j⟩
    have hk (k : Fin 2) :
        flatSites D L (t,(Gluing.flat D).step k x) =
          ⟨((sheetEquiv D).symm x).1,(t,((sheetEquiv D).symm x).2+![(1,0),(0,1)] k)⟩ := by
      change Sigma.mk (β := fun i => Vertex L (Sheet D i))
        ((sheetEquiv D).symm ((Gluing.flat D).step k x)).1
        (t,((sheetEquiv D).symm ((Gluing.flat D).step k x)).2) = _
      rw [flat_sheet]
    fin_cases j
    · rfl
    · exact hk 0
    · exact hk 1
  · exact Finset.sum_congr rfl fun i _ => congrArg Real.log (rectangular_partition β L (D i 0) (D i 1))

variable {I : Type} [Fintype I]

/-- Along the even widths the error is bounded by the number of sheets
times a common arbitrarily small linear error. -/
theorem flat_pressure_bound [DecidableEq I] {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) :
    ∀ᶠ R in Cylinder.Shape.widths, ∀ (β : Length.Band) (D : Shape I) (L : ℕ+),
      R ≤ L → L.val ≤ C*R.val → (∀ i j, R ≤ D i j) →
        (∀ i j, (D i j).val ≤ C*R.val) →
      |value β (network L ((Gluing.flat D).step 0) ((Gluing.flat D).step 1)) Finset.univ -
        (Fintype.card (Cell D) : ℝ)*L.val*Strip.Flat.pressure β| ≤
        (Fintype.card I : ℝ)*ε*R.val := by
  filter_upwards [Strip.Flat.log_upper hε hC] with R hR β D L hL hL' hD hD'
  let A (i : I) : ℝ := (L.val : ℝ)*(D i 0).val*(D i 1).val*Strip.Flat.pressure β
  have hA : (Fintype.card (Cell D) : ℝ)*L.val*Strip.Flat.pressure β = ∑ i, A i := by
    rw [card_cells,Nat.cast_sum,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [A,Nat.cast_mul]
    ring
  rw [flat_value_eq,hA,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : I, ε*R.val := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hl := Light.Slab.Flat.log_lower (Length.in_band β.property).1.le (Strip.Pressure.input β) L (D i 0) (D i 1)
      have hu := hR β L (D i 0) (D i 1) hL (hD i 0) (hD i 1) hL' (hD' i 0) (hD' i 1)
      change A i ≤ Real.log (Light.Slab.Flat.full (β : ℝ) L (D i 0) (D i 1)) at hl
      change Real.log (Light.Slab.Flat.full (β : ℝ) L (D i 0) (D i 1)) ≤ A i+ε*R.val at hu
      rw [abs_of_nonneg (sub_nonneg.mpr hl)]
      linarith only [hu]
    _ = _ := by simp [nsmul_eq_mul,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Periodic
end
